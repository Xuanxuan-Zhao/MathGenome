import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RelSpec

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.QuasiCoherentAffineTest Specs.SchemeFoundations.RelativeSpectrum
open SchemeFoundations.AffineMorphismCriterion
open Specs.GeoVolumeTwo.RelSpec
universe u
noncomputable section
namespace GeoVolumeTwo.RelSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem charts : Specs.GeoVolumeTwo.RelSpec.charts.{u} :=
  ⟨SchemeFoundations.RelativeSpectrum.relativeSpectrum_gluing, relative_spectrum_affine,
    affine_reconstruction, SchemeFoundations.RelativeSpectrum.relativeSpectrum_represents⟩

variable {S : Scheme.{u}}

private theorem chartIso (B : QCAlgebra S) :
    Nonempty (testAlgebra (relativeSpectrum S B) ≅ B.obj) := by
  obtain ⟨G⟩ := charts.1 S B
  obtain ⟨e, _⟩ := (relative_spectrum_affine S B).2 G
  exact ⟨e⟩

/-- The identity of the algebra gives an isomorphism to the representing
object. Postcomposition with it realizes the canonical map on functions. -/
theorem functions_bijective (X Y : Over S) (hX : IsAffineHom X.hom) :
    Function.Bijective (fun f : Y ⟶ X => testAlgebraMap f) := by
  let h := affine_pushforward_quasiCoherent X.hom hX
  let B : QCAlgebra S := ⟨testAlgebra X, h⟩
  obtain ⟨r⟩ := (affine_reconstruction X.hom hX h).1
  let i : X ⟶ relativeSpectrum S B := (r.homEquiv (X := X)).symm (𝟙 B.obj)
  have hi : IsIso i := (affine_reconstruction X.hom hX h).2 r
  let e : (Y ⟶ X) ≃ (B.obj ⟶ testAlgebra Y) :=
    (Iso.homCongr (Iso.refl Y) (asIso i)).trans r.homEquiv
  suffices (fun f : Y ⟶ X => testAlgebraMap f) = e by rw [this]; exact e.bijective
  funext f
  change testAlgebraMap f = r.homEquiv (𝟙 Y ≫ f ≫ i)
  rw [Category.id_comp, r.homEquiv_comp, show r.homEquiv i = 𝟙 B.obj from
    Equiv.apply_symm_apply _ _]
  change testAlgebraMap f = 𝟙 B.obj ≫ testAlgebraMap f
  rw [Category.id_comp]

theorem duality : Specs.GeoVolumeTwo.RelSpec.duality.{u} := by
  intro S
  constructor
  · constructor
    intro X Y f g h
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply (functions_bijective X.unop.obj Y.unop.obj X.unop.property).1
    exact congrArg (fun t : (direct S).obj X ⟶ (direct S).obj Y => t.hom) h
  · constructor
    intro X Y a
    obtain ⟨f, hf⟩ := (functions_bijective X.unop.obj Y.unop.obj X.unop.property).2 a.hom
    refine ⟨(ObjectProperty.homMk (X := Y.unop) (Y := X.unop) f).op, ?_⟩
    apply ObjectProperty.hom_ext
    exact hf
  · constructor
    intro B
    obtain ⟨e⟩ := chartIso B
    let X : Aff S := ⟨relativeSpectrum S B, (relative_spectrum_affine S B).1⟩
    exact ⟨op X, ⟨ObjectProperty.isoMk _ e⟩⟩

theorem tensor : Specs.GeoVolumeTwo.RelSpec.tensor.{u} := by
  intro X Y S T f g p q H hf U V hU hV h
  have w : q ⁻¹ᵁ V = p ⁻¹ᵁ (f ⁻¹ᵁ U) ⊓ q ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage,
      inf_eq_right.mpr (q.preimage_mono h)]
  have a := (isIso_pushoutSection_iff H h le_rfl w).mp
    (isIso_pushoutSection_of_isAffineOpen H h le_rfl w hU hV (hU.preimage f))
  simpa only [Scheme.Hom.appLE_eq_app] using a

theorem comparison : Specs.GeoVolumeTwo.RelSpec.comparison.{u} := by
  intro S T g e e'
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_⟩
  · exact Functor.isoWhiskerLeft ((direct S).inv ⋙ (affinePull g).op)
      (direct T).asEquivalence.unitIso.symm
  · exact Functor.isoWhiskerRight (direct S).asEquivalence.unitIso.symm
      ((affinePull g).op ⋙ direct T)
  · intro B
    obtain ⟨i⟩ := chartIso B
    let X : Aff S := ⟨relativeSpectrum S B, (relative_spectrum_affine S B).1⟩
    let j : (direct S).obj (op X) ≅ B := ObjectProperty.isoMk _ i
    let k := (direct S).asEquivalence.unitIso.app (op X) ≪≫ (direct S).inv.mapIso j
    exact ⟨(affine S).ι.mapIso k.unop⟩

private theorem finite_congr {A B : AlgebraSheaf S} (e : A ≅ B) (U : S.Opens) :
    (algebraSections A U).hom.hom.Finite ↔ (algebraSections B U).hom.hom.Finite := by
  let i := (Under.forget _ ⋙ sheafToPresheaf _ _ ⋙
    (evaluation _ _).obj (op U)).mapIso e
  apply RingHom.finite_respectsIso.arrow_mk_iso_iff
  refine Arrow.isoMk (Iso.refl _) i ?_
  change 𝟙 _ ≫ (algebraSections B U).hom =
    (algebraSections A U).hom ≫ e.hom.right.hom.app (op U)
  rw [Category.id_comp]
  exact (NatTrans.congr_app (congrArg (fun f => f.hom) (Under.w e.hom)) (op U)).symm

theorem finite : Specs.GeoVolumeTwo.RelSpec.finite.{u} := by
  intro S B
  obtain ⟨e⟩ := chartIso B
  constructor
  · intro h U hU
    exact (finite_congr e U).mp (IsFinite.finite_app _ U hU)
  · intro h
    have ha : IsAffineHom (relativeSpectrum S B).hom := (relative_spectrum_affine S B).1
    exact ⟨fun U hU => (finite_congr e U).mpr (h U hU)⟩

private theorem transfer {M N : S.Modules} (e : M ≅ N) :
    (IsFiniteLocallyFree M → IsFiniteLocallyFree N) ∧
    ∀ d, IsLocallyFreeOfRank M d → IsLocallyFreeOfRank N d := by
  constructor
  · intro h x
    obtain ⟨U, hx, d, ⟨i⟩⟩ := h x
    exact ⟨U, hx, d, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ i⟩⟩
  · intro d h x
    obtain ⟨U, hx, ⟨i⟩⟩ := h x
    exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ i⟩⟩

theorem locallyFree : Specs.GeoVolumeTwo.RelSpec.locallyFree.{u} := by
  intro S B
  obtain ⟨i⟩ := chartIso B
  let e := (underlyingModule S).mapIso i
  have ha := (relative_spectrum_affine S B).1
  exact ⟨⟨fun h => (transfer e).1 h.2, fun h => ⟨ha, (transfer e.symm).1 h⟩⟩,
    fun d => ⟨fun h => (transfer e).2 d h.2, fun h => ⟨ha, (transfer e.symm).2 d h⟩⟩⟩

variable {T U : Scheme.{u}}
open CategoryTheory.Functor

def affinePullId (S : Scheme.{u}) : affinePull (𝟙 S) ≅ 𝟭 (Aff S) :=
  NatIso.ofComponents (fun X => (affine S).isoMk ((baseChangeId S).app X.obj))
    (fun f => by
      apply ObjectProperty.hom_ext
      exact (baseChangeId S).hom.naturality f.hom)

def affinePullComp (h : U ⟶ T) (g : T ⟶ S) :
    affinePull (h ≫ g) ≅ affinePull g ⋙ affinePull h :=
  NatIso.ofComponents (fun X => (affine U).isoMk ((baseChangeComp h g).app X.obj))
    (fun f => by
      apply ObjectProperty.hom_ext
      exact (baseChangeComp h g).hom.naturality f.hom)

instance directEquivalence (S : Scheme.{u}) : (direct S).IsEquivalence := duality S

def extendId (S : Scheme.{u}) : extend (𝟙 S) ≅ 𝟭 (QCAlgebra S) :=
  isoWhiskerLeft (direct S).inv
    (isoWhiskerRight (NatIso.op (affinePullId S).symm) (direct S)) ≪≫
    (direct S).asEquivalence.counitIso

def extendComp (h : U ⟶ T) (g : T ⟶ S) :
    extend (h ≫ g) ≅ extend g ⋙ extend h :=
  isoWhiskerLeft (direct S).inv
    (isoWhiskerRight (NatIso.op (affinePullComp h g).symm) (direct U)) ≪≫
  isoWhiskerLeft ((direct S).inv ⋙ (affinePull g).op)
    (isoWhiskerRight (direct T).asEquivalence.unitIso ((affinePull h).op ⋙ direct U))

/-- In the coordinates of the input algebra itself, extension has the
universal property of the tensor product over each pair of affine opens. -/
theorem extend_tensor (g : T ⟶ S) (B : QCAlgebra S)
    {W : S.Opens} {V : T.Opens} (hW : IsAffineOpen W) (hV : IsAffineOpen V)
    (h : V ≤ g ⁻¹ᵁ W) :
    ∃ a : (algebraSections B.obj W).right ⟶ (algebraSections ((extend g).obj B).obj V).right,
      IsPushout (algebraSections B.obj W).hom (g.appLE W V h) a
        (algebraSections ((extend g).obj B).obj V).hom := by
  let X := ((direct S).inv.obj B).unop
  let f := X.obj.hom
  let e : testAlgebra X.obj ≅ B.obj :=
    (qc S).ι.mapIso ((direct S).asEquivalence.counitIso.app B)
  let i := (Under.forget _ ⋙ sheafToPresheaf _ _ ⋙
    (evaluation _ _).obj (op W)).mapIso e
  have H := tensor (IsPullback.of_hasPullback f g) X.property hW hV h
  refine ⟨i.inv ≫ (pullback.fst f g).appLE (f ⁻¹ᵁ W) (pullback.snd f g ⁻¹ᵁ V)
    (by rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
        exact (pullback.snd f g).preimage_mono h), ?_⟩
  refine H.of_iso (.refl _) i (.refl _) (.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
    exact NatTrans.congr_app (congrArg (fun t => t.hom) (Under.w e.hom)) (op W)
  · simp
  · rw [Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

end GeoVolumeTwo.RelSpec
