import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSectionCoordinate

open AlgebraicGeometry CategoryTheory MvPolynomial
universe u
namespace GeoVolumeTwo.EtaSectionCoordinate
set_option backward.isDefEq.respectTransparency.types false

private noncomputable def shift {D : Type u} [CommRing D] (a : D) :
    MvPolynomial Unit D ≃ₐ[D] MvPolynomial Unit D :=
  AlgEquiv.ofAlgHom (aeval fun i => X i - C a) (aeval fun i => X i + C a)
    (by ext i; simp) (by ext i; simp)

private lemma coordinate {D B : Type u} [CommRing D] [CommRing B] [Algebra D B]
    (h : (algebraMap D B).IsStandardSmoothOfRelativeDimension 1)
    (r : B →ₐ[D] D) :
    ∃ g : MvPolynomial Unit D →ₐ[D] B, g.toRingHom.Etale ∧ r (g (X ())) = 0 := by
  obtain ⟨f, hf, he⟩ := h.exists_etale_mvPolynomial
  let F : MvPolynomial (Fin 1) D →ₐ[D] B :=
    { f with commutes' := fun d => DFunLike.congr_fun hf d }
  let e := renameEquiv D (Equiv.ofUnique Unit (Fin 1))
  let G := F.comp e.toAlgHom
  have hG : G.toRingHom.Etale := RingHom.Etale.respectsIso.2 f e.toRingEquiv he
  let a := r (G (X ()))
  refine ⟨G.comp (shift a).toAlgHom, RingHom.Etale.respectsIso.2 _ (shift a).toRingEquiv hG, ?_⟩
  change r (G (aeval (fun i : Unit => X i - C a) (X ()))) = 0
  rw [aeval_X, map_sub, map_sub, ← algebraMap_eq, G.commutes, r.commutes]
  exact sub_self _

private lemma retract {D : Type u} [CommRing D] (Y : SchemeOverRing D)
    (s : Spec (.of D) ⟶ Y.left) (hs : s ≫ Y.hom = 𝟙 _)
    (B : CommRingCat.{u}) (f : CommRingCat.of D ⟶ B)
    (j : Spec B ⟶ Y.left) [IsOpenImmersion j]
    (hj : j ≫ Y.hom = Spec.map f) (hr : Set.range s ⊆ Set.range j) :
    ∃ r : B ⟶ CommRingCat.of D, f ≫ r = 𝟙 _ ∧ Spec.map r ≫ j = s := by
  let r := Spec.preimage (IsOpenImmersion.lift j s hr)
  have h : Spec.map r ≫ j = s := by
    unfold r
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  refine ⟨r, Spec.map_injective ?_, h⟩
  rw [Spec.map_comp, ← hj, ← Category.assoc, h, hs, Spec.map_id]

theorem sectionCoordinate : Specs.GeoVolumeTwo.EtaSectionCoordinate.sectionCoordinate.{u} := by
  intro D _ _ _ Y hY s hs
  let x := IsLocalRing.closedPoint D
  obtain ⟨U, hU, V, hV, hx, i, h⟩ :=
    hY.exists_isStandardSmoothOfRelativeDimension (s x)
  have hu : U = ⊤ := by
    have hx' : (s ≫ Y.hom) x ∈ U := i hx
    rw [hs] at hx'
    exact IsLocalRing.closed_point_mem_iff.mp hx'
  subst U
  let B := Γ(Y.left, V)
  let f : CommRingCat.of D ⟶ B :=
    (Scheme.ΓSpecIso (.of D)).inv ≫ Y.hom.appLE ⊤ V i
  have hf : f.hom.IsStandardSmoothOfRelativeDimension 1 := by
    unfold f
    rw [CommRingCat.hom_comp]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_left_isIso
      _ _).mpr h
  have hj : hV.fromSpec ≫ Y.hom = Spec.map f := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec Y.hom hU hV i,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, Spec.map_comp]
  have hr : Set.range s ⊆ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    exact (Scheme.preimage_eq_top_of_closedPoint_mem s hx).ge (show z ∈ ⊤ from trivial)
  obtain ⟨r, hfr, hrj⟩ := retract Y s hs B f hV.fromSpec hj hr
  let : Algebra D B := f.hom.toAlgebra
  let R : B →ₐ[D] D := { r.hom with
    commutes' := fun d => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hfr) d }
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 D B := hf
  let : Algebra.IsStandardSmooth D B :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have hn : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing D B
  obtain ⟨g, he, hz⟩ := coordinate hf R
  exact ⟨B, inferInstance, inferInstance, hn, hV.fromSpec, R, g, inferInstance, hj, hrj, he, hz⟩

end GeoVolumeTwo.EtaSectionCoordinate
