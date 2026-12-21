import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.LieFunctor
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.QuotientLie

open Function Set
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.QuotientLie

theorem cosetGroup_iff_normal : cosetGroup_iff_normalType := by
  intro G _ H
  constructor
  · rintro ⟨K, f, hf⟩
    let := K
    have hker : f.ker = H := by
      ext x
      rw [MonoidHom.mem_ker, ← f.map_one, congrFun hf x, congrFun hf 1,
        QuotientGroup.eq, mul_one, H.inv_mem_iff]
    rw [← hker]
    infer_instance
  · intro hn
    let := hn
    exact ⟨QuotientGroup.Quotient.group H, QuotientGroup.mk' H, rfl⟩

theorem quotientLieGroup : quotientLieGroupType := by
  intro E G F _ _ _ _ _ _ _ _ mG _ _ _ _ H _ _ _ _ mQ hp
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let Q := G ⧸ H
  let π : G →* Q := QuotientGroup.mk' H
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z.1
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective z.2
    obtain ⟨U, s, hU, hxU, hs, _, hsπ⟩ := cosetLocalSection H hp x
    obtain ⟨V, t, hV, hyV, ht, _, htπ⟩ := cosetLocalSection H hp y
    have hz : z ∈ U ×ˢ V := ⟨hx ▸ hxU, hy ▸ hyV⟩
    have hs' : ContMDiffOn (J.prod J) I ∞ (s ∘ Prod.fst) (U ×ˢ V) :=
      hs.comp contMDiffOn_fst (fun _ hz => hz.1)
    have ht' : ContMDiffOn (J.prod J) I ∞ (t ∘ Prod.snd) (U ×ˢ V) :=
      ht.comp contMDiffOn_snd (fun _ hz => hz.2)
    have hm := hp.1.comp_contMDiffOn (hs'.mul ht')
    refine (hm.congr ?_).contMDiffAt ((hU.prod hV).mem_nhds hz)
    intro w hw
    change w.1 * w.2 = π (s w.1 * t w.2)
    rw [map_mul]
    exact congrArg₂ (· * ·) (hsπ _ hw.1).symm (htπ _ hw.2).symm
  · intro z
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective z
    obtain ⟨U, s, hU, hxU, hs, _, hsπ⟩ := cosetLocalSection H hp x
    have hm := hp.1.comp_contMDiffOn hs.inv
    refine (hm.congr ?_).contMDiffAt (hU.mem_nhds (hx ▸ hxU))
    intro w hw
    change w⁻¹ = π ((s w)⁻¹)
    rw [map_inv]
    exact congrArg Inv.inv (hsπ _ hw).symm

private theorem lieQuotient_compatibility
    {L M : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    (p : L →ₗ⁅ℝ⁆ M) (hp : Surjective p) :
    ∃ e : (L ⧸ p.ker) ≃ₗ⁅ℝ⁆ M,
      ∀ v : L, e (LieSubmodule.Quotient.mk (N := p.ker) v) = p v := by
  have h : Bijective p.range.incl := by
    constructor
    · exact Subtype.val_injective
    · intro y
      obtain ⟨v, rfl⟩ := hp y
      exact ⟨⟨p v, ⟨v, rfl⟩⟩, rfl⟩
  refine ⟨p.quotKerEquivRange.trans (LieEquiv.ofBijective p.range.incl h), ?_⟩
  intro v
  rfl

theorem exists_quotientLieExactSequence : exists_quotientLieExactSequenceType := by
  intro E G _ _ _ _ _ _ _ _ _ _ H _ hH
  let I := 𝓘(ℝ, E)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := E) (G := G)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := E) (G := G)
  obtain ⟨L, hL, c, mH, lH, hinc, ⟨e, he⟩, _, _⟩ := closedSubgroup.{_, _, 0, 0, 0} (E := E) H hH
  let A : Submodule ℝ E := L.toSubmodule
  obtain ⟨t, s, A', B, hA', hAB, d, mQ, _, hp, _, hd, hker, _⟩ :=
    exists_cosetIsotropy (E := E) H hH
  have hA : (A : Set E) = Specs.GeoEleven.ClosedDirections.directionsValue H := hL
  have hAA' : A = A' := SetLike.coe_injective (hA.trans hA'.symm)
  let J := 𝓘(ℝ, A)
  let K := 𝓘(ℝ, B)
  let := t
  let := s
  let : ChartedSpace A H := c
  let := d
  let : IsManifold J ∞ H := mH
  let := mQ
  let : LieGroup J ∞ H := lH
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set G))
  let : LieGroup K ∞ (G ⧸ H) := quotientLieGroup (E := E) (F := B) H hp
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := A) (G := H)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := A) (G := H)
  let := Specs.GeoEleven.TangentLie.tangentLieRingValue (E := B) (G := G ⧸ H)
  let := Specs.GeoEleven.TangentLie.tangentLieAlgebraValue (E := B) (G := G ⧸ H)
  obtain ⟨i, hi⟩ := exists_lieHomDifferential (E := A) (F := E) H.subtype hinc.1.1
  obtain ⟨p, hπ⟩ := exists_lieHomDifferential (E := E) (F := B) (QuotientGroup.mk' H) hp.1
  have hi' (v : GroupLieAlgebra J H) : i v = (e v : GroupLieAlgebra I G) :=
    (hi v).trans (he v).symm
  have hpi' (v : GroupLieAlgebra I G) :
      p v = (show B from mfderiv I K (QuotientGroup.mk : G → G ⧸ H) (1 : G) v) := by
    exact (hπ v).trans (groupHomDifferential_apply (E := E) (F := B) (QuotientGroup.mk' H) v)
  have hsurj : Surjective p := by
    intro w
    obtain ⟨v, hv⟩ := hd w
    exact ⟨v, (hpi' v).trans hv⟩
  refine ⟨t, s, A, B, hA, hAA'.symm ▸ hAB, c, d, mH, mQ, lH, inferInstance,
    hinc, hp, i, p, hi, hπ, ?_, ?_, hsurj, lieQuotient_compatibility p hsurj⟩
  · intro v w hvw
    apply e.injective
    exact Subtype.ext ((hi' v).symm.trans (hvw.trans (hi' w)))
  · have hiRange : LinearMap.range i.toLinearMap = A := by
      ext v
      change (∃ w, i w = v) ↔ v ∈ L
      constructor
      · rintro ⟨w, rfl⟩
        rw [hi' w]
        exact (e w).prop
      · intro hv
        obtain ⟨w, hw⟩ := e.surjective ⟨v, hv⟩
        exact ⟨w, (hi' w).trans (congrArg Subtype.val hw)⟩
    refine hiRange.trans (hAA'.trans (hker.symm.trans ?_))
    apply Submodule.ext
    intro v
    change (mfderiv I K (QuotientGroup.mk : G → G ⧸ H) (1 : G) v = 0) ↔ p v = 0
    exact Iff.of_eq (congrArg (fun b : B => b = 0) (hpi' v).symm)

end GeoEleven
