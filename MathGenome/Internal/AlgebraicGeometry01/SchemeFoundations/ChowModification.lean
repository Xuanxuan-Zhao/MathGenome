import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowModification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SchematicClosure
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry Function

universe u

namespace SchemeFoundations.ChowModification

open Specs.SchemeFoundations.RelativeProjectiveSpace
open SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open ProjectiveMorphismCalculus

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Enlarge an affine neighbourhood by disjoint affine neighbourhoods of the
generic points of the components it misses. -/
private theorem exists_affine_neighbourhood_genericPoints
    (X : Scheme.{u}) [NoetherianSpace X] (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ genericPoints X ⊆ U := by
  classical
  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let I := {C : irreducibleComponents X // Disjoint (C.1 : Set X) (W : Set X)}
  have : Finite (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents
  let other (C : I) : Set X := ⋃₀ (irreducibleComponents X \ {C.1.1})
  have hc (C : I) : IsClosed (other C) := by
    rw [show other C = ⋃₀ (irreducibleComponents X \ {C.1.1}) from rfl, Set.sUnion_eq_biUnion]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun D hD => isClosed_of_mem_irreducibleComponents D hD.1
  let O (C : I) : X.Opens := ⟨(other C)ᶜ, (hc C).isOpen_compl⟩
  have hη (C : I) : (genericPoints.ofComponent C.1).1 ∈ O C := by
    change (genericPoints.ofComponent C.1).1 ∉ other C
    rintro ⟨D, hD, hηD⟩
    have hCD : C.1.1 ⊆ D :=
      (genericPoints.isGenericPoint_ofComponent C.1).mem_closed_set_iff
        (isClosed_of_mem_irreducibleComponents D hD.1) |>.mp hηD
    exact hD.2 (Set.mem_singleton_iff.mpr (Set.Subset.antisymm
      (C.1.2.2 hD.1.1 hCD) hCD))
  have hOC (C : I) : (O C : Set X) ⊆ C.1.1 := by
    intro y hy
    have hy' : y ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨D, hD, hyD⟩ := hy'
    by_cases h : D = C.1.1
    · exact h ▸ hyD
    · exact False.elim (hy ⟨D, ⟨hD, h⟩, hyD⟩)
  choose V hV hηV hVO using fun C : I => exists_isAffineOpen_mem_and_subset (hη C)
  have hdisj : Pairwise (Disjoint on V) := by
    intro C D hCD
    rw [Function.onFun, ← Opens.coe_disjoint, Set.disjoint_left]
    intro y hyC hyD
    have hy : y ∈ other C :=
      ⟨D.1.1, ⟨D.1.2, fun h => hCD (Subtype.ext (Subtype.ext h.symm))⟩, hOC D (hVO D hyD)⟩
    exact hVO C hyC hy
  have hWdisj : Disjoint W (⨆ C, V C) := by
    rw [← Opens.coe_disjoint, Set.disjoint_left]
    intro y hyW hyV
    obtain ⟨C, hyC⟩ := Opens.mem_iSup.mp hyV
    exact Set.disjoint_left.mp C.2 (hOC C (hVO C hyC)) hyW
  refine ⟨W ⊔ ⨆ C, V C, hW.sup_of_disjoint (IsAffineOpen.iSup_of_disjoint hV hdisj) hWdisj,
    (le_sup_left : W ≤ W ⊔ iSup V) hxW, ?_⟩
  intro y hy
  let C := genericPoints.component ⟨y, hy⟩
  by_cases h : y ∈ W
  · exact (le_sup_left : W ≤ W ⊔ iSup V) h
  have hC : Disjoint (C.1 : Set X) (W : Set X) :=
    ((genericPoints.isGenericPoint ⟨y, hy⟩).disjoint_iff W.isOpen).2 h
  let D : I := ⟨C, hC⟩
  have he : (genericPoints.ofComponent D.1).1 = y :=
    (genericPoints.isGenericPoint_ofComponent D.1).eq (genericPoints.isGenericPoint ⟨y, hy⟩)
  exact (le_sup_right : iSup V ≤ W ⊔ iSup V) (Opens.mem_iSup.mpr ⟨D, he ▸ hηV D⟩)

private theorem exists_finite_affine_cover_genericPoints
    (X : Scheme.{u}) [NoetherianSpace X] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ ∧
      ∀ i, genericPoints X ⊆ U i := by
  classical
  choose V ha hx hg using exists_affine_neighbourhood_genericPoints X
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (V x : Set X)) (fun x => (V x).isOpen) (by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s, inferInstance, fun i => V i, fun i => ha i, ?_, fun i => hg i⟩
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨his, hix⟩ := Set.mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨⟨i, his⟩, hix⟩

private theorem dense_iInf_of_genericPoints {X : Scheme.{u}} {ι : Type u} [Finite ι]
    (U : ι → X.Opens) (hU : ∀ i, genericPoints X ⊆ U i) :
    Dense ((iInf U : X.Opens) : Set X) := by
  have h : genericPoints X ⊆ ((iInf U : X.Opens) : Set X) := by
    rw [Opens.coe_iInf]
    exact Set.subset_iInter hU
  exact (show Dense (genericPoints X) from dense_iff_closure_eq.mpr genericPoints.closure).mono h

/-- Each finite type affine has a closed embedding into a standard chart of
some projective space, compatible with the map to the affine base. -/
private theorem affine_chart_embedding (A : CommRingCat.{u}) {Y : Scheme.{u}}
    (f : Y ⟶ Spec A) [IsAffine Y] [LocallyOfFiniteType f] :
    ∃ (n : ℕ) (W : (projectiveSpace (Spec A) n).left.Opens) (j : Y ⟶ W),
      IsClosedImmersion j ∧ j ≫ W.ι ≫ (projectiveSpace (Spec A) n).hom = f := by
  let R := Γ(Y, ⊤)
  let r : A ⟶ R := (Scheme.ΓSpecIso A).inv ≫ f.appTop
  have hf : r.hom.FiniteType := by
    have hf' : (f.appTop).hom.FiniteType :=
      (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp inferInstance
    have hIso : Function.Surjective (Scheme.ΓSpecIso A).inv :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).2
    exact hf'.comp (RingHom.FiniteType.of_surjective _ hIso)
  let _ : Algebra A R := r.hom.toAlgebra
  have : Algebra.FiniteType A R := RingHom.finiteType_algebraMap.mp hf
  obtain ⟨n, a, ha⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A R)
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec A) n
  let W := C.opens ⟨0, Nat.zero_lt_succ n⟩
  let σ := ULift.{u} (CoordinateIndices (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))
  let eqv : σ ≃ Fin n := Equiv.ulift.trans
    (RelativeProjectiveSpace.coordinateIndicesEquiv _).symm
  let b := a.comp (MvPolynomial.renameEquiv A eqv).toAlgHom
  have hb : Function.Surjective b := ha.comp (MvPolynomial.renameEquiv A eqv).surjective
  obtain ⟨E⟩ := RelativeProjectiveSpace.affineSpecialization A σ
  let e : W.toScheme ≅ Spec (CommRingCat.of (MvPolynomial σ A)) :=
    C.affineIso _ ≪≫ (Over.forget _).mapIso E
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom b.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hb
  refine ⟨n, W, Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom b.toRingHom) ≫ e.inv,
    inferInstance, ?_⟩
  have he : e.hom ≫ (affinePolynomialSpec A σ).hom =
      W.ι ≫ (projectiveSpace (Spec A) n).hom := by
    change (C.affineIso _).hom ≫ E.hom.left ≫ (affinePolynomialSpec A σ).hom = _
    rw [Over.w, C.over]
  rw [← he]
  simp only [Category.assoc]
  rw [← Category.assoc e.inv e.hom, Iso.inv_hom_id, Category.id_comp]
  change Y.toSpecΓ ≫ Spec.map (CommRingCat.ofHom b.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial σ A)) = f
  rw [← Spec.map_comp]
  have hr : CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial σ A) ≫
      CommRingCat.ofHom b.toRingHom = r := by
    ext t
    exact b.commutes t
  rw [hr]
  change Y.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso A).inv ≫ f.appTop) = f
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private theorem projective_id (A : CommRingCat.{u}) :
    ClassicallyProjective (𝟙 (Spec A)) := by
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec A) 0
  let σ := ULift.{u} (CoordinateIndices (0 : Fin 1))
  have : IsEmpty σ := ⟨fun x => x.down.property (Fin.eq_zero _)⟩
  obtain ⟨E⟩ := RelativeProjectiveSpace.affineSpecialization A σ
  have htop : C.opens 0 = ⊤ := by simpa using C.cover
  have : IsIso (C.opens 0).ι := by rw [htop, ← Scheme.topIso_hom]; infer_instance
  let r : A ≅ CommRingCat.of (MvPolynomial σ A) :=
    (MvPolynomial.isEmptyRingEquiv A σ).symm.toCommRingCatIso
  have hr : r.hom = CommRingCat.ofHom MvPolynomial.C := by
    apply CommRingCat.hom_ext
    exact MvPolynomial.isEmptyRingEquiv_symm_toRingHom (σ := σ) A
  have : IsIso (affinePolynomialSpec A σ).hom := by
    change IsIso (Spec.map (CommRingCat.ofHom MvPolynomial.C : A ⟶ _))
    rw [← hr]
    infer_instance
  have : IsIso ((projectiveSpace (Spec A) 0).hom) := by
    have H : (C.affineIso 0).hom ≫ E.hom.left ≫ (affinePolynomialSpec A σ).hom =
        (C.opens 0).ι ≫ (projectiveSpace (Spec A) 0).hom := by rw [Over.w, C.over]
    have : IsIso (E.hom.left) := (Over.forget _).map_isIso E.hom
    have : IsIso ((C.opens 0).ι ≫ (projectiveSpace (Spec A) 0).hom) := by
      rw [← H]
      infer_instance
    exact IsIso.of_isIso_comp_left (C.opens 0).ι _
  exact ⟨0, inv (projectiveSpace (Spec A) 0).hom, inferInstance, IsIso.inv_hom_id _⟩

/-- A finite family of projective spaces has a common projective product.
The lifting assertion supplies its diagonal map on the common open. -/
private theorem finite_projective_product (A : CommRingCat.{u}) (ι : Type u) [Finite ι]
    (n : ι → ℕ) {W : Scheme.{u}} (w : W ⟶ Spec A)
    (k : ∀ i, W ⟶ (projectiveSpace (Spec A) (n i)).left)
    (hk : ∀ i, k i ≫ (projectiveSpace (Spec A) (n i)).hom = w) :
    ∃ (P : Scheme.{u}) (s : P ⟶ Spec A)
      (p : ∀ i, P ⟶ (projectiveSpace (Spec A) (n i)).left) (l : W ⟶ P),
      ClassicallyProjective s ∧
        (∀ i, p i ≫ (projectiveSpace (Spec A) (n i)).hom = s) ∧
        l ≫ s = w ∧ ∀ i, l ≫ p i = k i := by
  classical
  have := Fintype.ofFinite ι
  have main (F : Finset ι) : ∃ (P : Scheme.{u}) (s : P ⟶ Spec A) (l : W ⟶ P),
      ClassicallyProjective s ∧ l ≫ s = w ∧
      ∀ i ∈ F, ∃ p : P ⟶ (projectiveSpace (Spec A) (n i)).left,
        p ≫ (projectiveSpace (Spec A) (n i)).hom = s ∧ l ≫ p = k i := by
    induction F using Finset.induction_on with
    | empty =>
        exact ⟨Spec A, 𝟙 _, w, projective_id A, Category.comp_id _, by simp⟩
    | @insert i F hi ih =>
        obtain ⟨P, s, l, hs, hl, hp⟩ := ih
        let t := (projectiveSpace (Spec A) (n i)).hom
        let v : pullback s t ⟶ Spec A := pullback.fst s t ≫ s
        let d : W ⟶ pullback s t := pullback.lift l (k i) (hl.trans (hk i).symm)
        have ht : ClassicallyProjective t := ⟨n i, 𝟙 _, inferInstance, Category.id_comp _⟩
        have hv : ClassicallyProjective v := classicallyProjective_comp _ _
          (classicallyProjective_baseChange (IsPullback.of_hasPullback s t).flip ht) hs
        refine ⟨pullback s t, v, d, hv, ?_, ?_⟩
        · exact (pullback.lift_fst_assoc l (k i) _ s).trans hl
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact ⟨pullback.snd s t, pullback.condition.symm, pullback.lift_snd _ _ _⟩
          · obtain ⟨p, hp₁, hp₂⟩ := hp r hr
            exact ⟨pullback.fst s t ≫ p, by rw [Category.assoc, hp₁],
              (pullback.lift_fst_assoc l (k i) _ p).trans hp₂⟩
  obtain ⟨P, s, l, hs, hl, hp⟩ := main Finset.univ
  choose p hp₁ hp₂ using fun i => hp i (Finset.mem_univ i)
  exact ⟨P, s, p, l, hs, hp₁, hl, hp₂⟩

/-- The graph with a closed first component is closed when the other factor
is separated over the base. -/
private theorem isClosedImmersion_pair {D X P S : Scheme.{u}} {f : X ⟶ S} {s : P ⟶ S}
    (a : D ⟶ X) (b : D ⟶ P) (h : a ≫ f = b ≫ s)
    [IsClosedImmersion a] [IsSeparated s] :
    IsClosedImmersion (pullback.lift a b h) := by
  let k : pullback (a ≫ f) s ⟶ pullback f s :=
    pullback.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _) (by simp [pullback.condition])
  have sq : IsPullback (pullback.fst (a ≫ f) s) k a (pullback.fst f s) := by
    have hk : k ≫ pullback.snd f s = pullback.snd (a ≫ f) s := pullback.lift_snd _ _ _
    refine IsPullback.of_bot (v₁₁ := k) (by rw [hk]; exact IsPullback.of_hasPullback _ _)
      ?_ (IsPullback.of_hasPullback f s)
    exact (pullback.lift_fst _ _ _).symm
  have : IsClosedImmersion k := MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    sq inferInstance
  let m : D ⟶ pullback (a ≫ f) s :=
    pullback.lift (𝟙 D) b ((Category.id_comp _).trans h)
  have hgraph (g : D ⟶ S) (w : g = b ≫ s) :
      IsClosedImmersion (pullback.lift (f := g) (𝟙 D) b ((Category.id_comp _).trans w)) := by
    subst g
    infer_instance
  have : IsClosedImmersion m := hgraph (a ≫ f) h
  have he : m ≫ k = pullback.lift a b h := by
    apply pullback.hom_ext <;> simp [m, k]
  rw [← he]
  infer_instance

/-- Restriction of a schematic image factors through every closed subscheme
through which the restricted original morphism factors. -/
private theorem restrict_image_factors {W Y D : Scheme.{u}} (j : W ⟶ Y) [QuasiCompact j]
    (O : Y.Opens) (d : D ⟶ O) [IsClosedImmersion d]
    (b : (j ⁻¹ᵁ O).toScheme ⟶ D) (hb : b ≫ d = j ∣_ O) :
    ∃ a : (j.imageι ⁻¹ᵁ O).toScheme ⟶ D, IsClosedImmersion a ∧
      a ≫ d = j.imageι ∣_ O := by
  obtain ⟨e, he⟩ := SchematicClosure.closure_restrict j O
  have hker : d.ker ≤ (j ∣_ O).imageι.ker := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι, ← hb]
    exact b.le_ker_comp d
  let a := IsClosedImmersion.lift d (j ∣_ O).imageι hker
  have ha : a ≫ d = (j ∣_ O).imageι := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (a ≫ d) := by rw [ha]; infer_instance
  have : IsClosedImmersion a := IsClosedImmersion.of_comp_isClosedImmersion a d
  exact ⟨e.inv ≫ a, inferInstance, by simp [ha, ← he]⟩

private theorem isIso_restrict_projection_of_graph {W Y X : Scheme.{u}}
    (j : W ⟶ Y) [QuasiCompact j] (a : Y ⟶ X) (U : X.Opens)
    [IsClosedImmersion (j ∣_ (a ⁻¹ᵁ U))] [IsIso ((j ≫ a) ∣_ U)] :
    IsIso ((j.imageι ≫ a) ∣_ U) := by
  obtain ⟨e, he⟩ := SchematicClosure.closure_restrict_of_closedImmersion j (a ⁻¹ᵁ U)
  have H : e.hom ≫ ((j.imageι ≫ a) ∣_ U) = (j ≫ a) ∣_ U := by
    rw [morphismRestrict_comp, ← Category.assoc, he, ← morphismRestrict_comp]
  have : IsIso (e.hom ≫ ((j.imageι ≫ a) ∣_ U)) := H.symm ▸ ‹IsIso ((j ≫ a) ∣_ U)›
  exact IsIso.of_isIso_comp_left e.hom _

private theorem isPullback_restrict_first {X P S : Scheme.{u}} (f : X ⟶ S) (s : P ⟶ S)
    (U : X.Opens) :
    IsPullback (pullback.fst f s ∣_ U) ((pullback.fst f s ⁻¹ᵁ U).ι ≫ pullback.snd f s)
      (U.ι ≫ f) s :=
  ((isPullback_morphismRestrict (pullback.fst f s) U).flip.paste_horiz
    (IsPullback.of_hasPullback f s).flip).flip

private theorem isPullback_restrict_second {X P S : Scheme.{u}} (f : X ⟶ S) (s : P ⟶ S)
    (B : P.Opens) :
    IsPullback (pullback.snd f s ∣_ B) ((pullback.snd f s ⁻¹ᵁ B).ι ≫ pullback.fst f s)
      (B.ι ≫ s) f :=
  ((isPullback_morphismRestrict (pullback.snd f s) B).flip.paste_horiz
    (IsPullback.of_hasPullback f s)).flip

/-- The portion of the graph closure over a projective chart projects as a
closed immersion. Its graph relation is already closed on that chart. -/
private theorem graph_image_closed_on_chart
    {X P Q S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    (s : P ⟶ S) (t : Q ⟶ S) (p : P ⟶ Q) (hp : p ≫ t = s)
    (U V : X.Opens) (hUV : U ≤ V) (W : Q.Opens) (a : V.toScheme ⟶ W)
    [IsClosedImmersion a] (ha : a ≫ W.ι ≫ t = V.ι ≫ f)
    (k : U.toScheme ⟶ P) (hk : U.ι ≫ f = k ≫ s)
    (hkp : k ≫ p = X.homOfLE hUV ≫ a ≫ W.ι)
    [QuasiCompact (pullback.lift U.ι k hk)] :
    IsClosedImmersion (((pullback.lift U.ι k hk).imageι ≫ pullback.snd f s) ∣_ (p ⁻¹ᵁ W)) := by
  let B := p ⁻¹ᵁ W
  let O := pullback.snd f s ⁻¹ᵁ B
  let j := pullback.lift U.ι k hk
  let H := pullback (p ∣_ W) a
  let m : H ⟶ B := pullback.fst (p ∣_ W) a
  let n : H ⟶ V.toScheme := pullback.snd (p ∣_ W) a
  let z : H ⟶ X := n ≫ V.ι
  let q : O.toScheme ⟶ B := pullback.snd f s ∣_ B
  let r : O.toScheme ⟶ X := O.ι ≫ pullback.fst f s
  have sq : IsPullback q r (B.ι ≫ s) f := isPullback_restrict_second f s B
  have hmn : m ≫ p ∣_ W = n ≫ a := pullback.condition
  have hcompat : m ≫ B.ι ≫ s = z ≫ f := by
    rw [← hp, ← morphismRestrict_ι_assoc, ← Category.assoc m, hmn, Category.assoc, ha]
    simp [z]
  let d := sq.lift m z hcompat
  have hdq : d ≫ q = m := sq.lift_fst _ _ _
  have hdr : d ≫ r = z := sq.lift_snd _ _ _
  have : IsClosedImmersion m := by dsimp [m]; infer_instance
  have : IsClosedImmersion d := by
    rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ sq.isoPullback.hom]
    have hh : d ≫ sq.isoPullback.hom = pullback.lift m z hcompat := by
      apply pullback.hom_ext <;> simp [hdq, hdr, sq.isoPullback_hom_fst, sq.isoPullback_hom_snd]
    rw [hh]
    exact isClosedImmersion_pair m z hcompat
  let E := j ⁻¹ᵁ O
  let b₁ : E.toScheme ⟶ B := (j ∣_ O) ≫ q
  let b₂ : E.toScheme ⟶ V.toScheme := E.ι ≫ X.homOfLE hUV
  have hb₁ : b₁ ≫ B.ι = E.ι ≫ k := by
    change (j ∣_ O) ≫ q ≫ B.ι = _
    rw [show q ≫ B.ι = O.ι ≫ pullback.snd f s from morphismRestrict_ι _ _,
      morphismRestrict_ι_assoc]
    exact congrArg (fun a => E.ι ≫ a) (pullback.lift_snd U.ι k hk)
  have hb₂ : b₁ ≫ p ∣_ W = b₂ ≫ a := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι,
      ← Category.assoc, hb₁, Category.assoc, hkp]
    simp [b₂]
  let b : E.toScheme ⟶ H := pullback.lift b₁ b₂ hb₂
  have hbd : b ≫ d = j ∣_ O := by
    apply sq.hom_ext
    · simp [hdq, b, m, b₁]
    · simp [hdr, b, n, z, b₂, r, j]
      rfl
  obtain ⟨g, hg, hgd⟩ := restrict_image_factors j O d b hbd
  have he : ((j.imageι ≫ pullback.snd f s) ∣_ B) = g ≫ m := by
    rw [morphismRestrict_comp, ← hgd, Category.assoc, hdq]
  rw [he]
  exact IsClosedImmersion.comp _ _

private theorem graph_image_iso_over_open
    {X P S : Scheme.{u}} (f : X ⟶ S) (s : P ⟶ S) [IsSeparated s]
    (U : X.Opens) (k : U.toScheme ⟶ P) (hk : U.ι ≫ f = k ≫ s)
    [QuasiCompact (pullback.lift U.ι k hk)] :
    IsIso (((pullback.lift U.ι k hk).imageι ≫ pullback.fst f s) ∣_ U) := by
  let j := pullback.lift U.ι k hk
  let a := pullback.fst f s
  let O := a ⁻¹ᵁ U
  have hja : j ≫ a = U.ι := by simp [j, a]
  have : IsIso ((j ≫ a) ∣_ U) := by
    rw [hja]
    exact (isPullback_morphismRestrict U.ι U).isIso_fst_of_mono inferInstance
  let q : O.toScheme ⟶ U := a ∣_ U
  let r : O.toScheme ⟶ P := O.ι ≫ pullback.snd f s
  have sq : IsPullback q r (U.ι ≫ f) s := isPullback_restrict_first f s U
  have hq : (j ∣_ O) ≫ q = (j ≫ a) ∣_ U := (morphismRestrict_comp j a U).symm
  have : IsIso ((j ∣_ O) ≫ q) := hq.symm ▸ ‹IsIso ((j ≫ a) ∣_ U)›
  have : IsClosedImmersion (j ∣_ O) := by
    rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ sq.isoPullback.hom]
    let l : (j ⁻¹ᵁ O).toScheme ⟶ pullback (U.ι ≫ f) s :=
      pullback.lift ((j ∣_ O) ≫ q) ((j ∣_ O) ≫ r)
        (by simpa only [Category.assoc] using congrArg (fun a => (j ∣_ O) ≫ a) sq.w)
    have hh : (j ∣_ O) ≫ sq.isoPullback.hom = l := by
      apply pullback.hom_ext <;> simp [l, sq.isoPullback_hom_fst, sq.isoPullback_hom_snd]
    rw [hh]
    exact isClosedImmersion_pair ((j ∣_ O) ≫ q) ((j ∣_ O) ≫ r) _
  exact isIso_restrict_projection_of_graph j a U

/-- Over each affine of the original cover, the corresponding component of
the second projection agrees with the prescribed map to projective space. -/
private theorem graph_image_preimage_le_chart
    {X P Q S : Scheme.{u}} (f : X ⟶ S)
    (s : P ⟶ S) (t : Q ⟶ S) [IsSeparated t] (p : P ⟶ Q) (hp : p ≫ t = s)
    (U V : X.Opens) (hUV : U ≤ V) (W : Q.Opens) (a : V.toScheme ⟶ W)
    (ha : a ≫ W.ι ≫ t = V.ι ≫ f)
    (k : U.toScheme ⟶ P) (hk : U.ι ≫ f = k ≫ s)
    (hkp : k ≫ p = X.homOfLE hUV ≫ a ≫ W.ι)
    [QuasiCompact (pullback.lift U.ι k hk)] :
    ((pullback.lift U.ι k hk).imageι ≫ pullback.fst f s) ⁻¹ᵁ V ≤
      ((pullback.lift U.ι k hk).imageι ≫ pullback.snd f s) ⁻¹ᵁ (p ⁻¹ᵁ W) := by
  let j := pullback.lift U.ι k hk
  let π := j.imageι ≫ pullback.fst f s
  let e := j.imageι ≫ pullback.snd f s
  let L := π ⁻¹ᵁ V
  let b : L.toScheme ⟶ Q := L.ι ≫ e ≫ p
  let c : L.toScheme ⟶ Q := (π ∣_ V) ≫ a ≫ W.ι
  have hπ : j.toImage ≫ π = U.ι := by simp [π, j]
  have he : j.toImage ≫ e = k := by simp [e, j]
  have hbase : b ≫ t = c ≫ t := by
    change (L.ι ≫ e ≫ p) ≫ t = ((π ∣_ V) ≫ a ≫ W.ι) ≫ t
    simp only [Category.assoc, hp, ha]
    rw [show (π ∣_ V) ≫ V.ι ≫ f = L.ι ≫ π ≫ f from morphismRestrict_ι_assoc _ _ _]
    simp only [e, π, Category.assoc, pullback.condition]
  have hleft : (j.toImage ∣_ L) ≫ b =
      (j.toImage ⁻¹ᵁ L).ι ≫ k ≫ p := by
    change (j.toImage ∣_ L) ≫ L.ι ≫ e ≫ p = _
    rw [morphismRestrict_ι_assoc, ← Category.assoc j.toImage e, he]
  have hright : (j.toImage ∣_ L) ≫ (π ∣_ V) =
      (j.toImage ⁻¹ᵁ L).ι ≫ X.homOfLE hUV := by
    rw [← cancel_mono V.ι]
    simp only [Category.assoc, Scheme.homOfLE_ι]
    rw [show (π ∣_ V) ≫ V.ι = L.ι ≫ π from morphismRestrict_ι _ _,
      morphismRestrict_ι_assoc, hπ]
  have hb : b = c := SchematicClosure.hom_ext_on_open j L t b c hbase (by
    rw [hleft]
    change _ = (j.toImage ∣_ L) ≫ (π ∣_ V) ≫ a ≫ W.ι
    rw [← Category.assoc (j.toImage ∣_ L), hright, Category.assoc, hkp])
  intro z hz
  have hh : b ⟨z, hz⟩ = c ⟨z, hz⟩ := congrArg (fun m : L.toScheme ⟶ Q => m ⟨z, hz⟩) hb
  change p (e z) ∈ W
  rw [show p (e z) = b ⟨z, hz⟩ by rfl, hh]
  exact (a ((π ∣_ V) ⟨z, hz⟩)).property

private theorem isImmersion_of_closed_on_cover_of_range
    {Z P : Scheme.{u}} (e : Z ⟶ P) {ι : Type u} (B : ι → P.Opens)
    (hcover : Set.range e ⊆ (iSup B : P.Opens))
    (hclosed : ∀ i, IsClosedImmersion (e ∣_ B i)) :
    IsImmersion e := by
  let C := iSup B
  have hr : Set.range e ⊆ Set.range C.ι := by simpa [C] using hcover
  let q := IsOpenImmersion.lift C.ι e hr
  have hq : q ≫ C.ι = e := IsOpenImmersion.lift_fac _ _ _
  let D (i : ι) := C.ι ⁻¹ᵁ B i
  have hD : iSup D = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.property
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  have : IsClosedImmersion q := by
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) D hD]
    intro i
    have hi : B i ≤ C := le_iSup B i
    have hs := (IsOpenImmersion.isPullback_lift_id (B i).ι C.ι
      (by simpa using hi : Set.range (B i).ι ⊆ Set.range C.ι)).flip
    have : IsIso (C.ι ∣_ B i) := by
      let h := isPullback_morphismRestrict C.ι (B i)
      have heq : (h.isoIsPullback _ _ hs).hom ≫ 𝟙 _ = C.ι ∣_ B i :=
        h.isoIsPullback_hom_fst _ _ hs
      rw [← heq]
      infer_instance
    have : IsClosedImmersion ((q ∣_ D i) ≫ (C.ι ∣_ B i)) := by
      rw [← morphismRestrict_comp]
      let P' (g : Z ⟶ P) : Prop := IsClosedImmersion (g ∣_ B i)
      have hh : P' e := hclosed i
      exact (hq.symm ▸ hh : P' (q ≫ C.ι))
    exact IsClosedImmersion.of_comp_isClosedImmersion (q ∣_ D i) (C.ι ∣_ B i)
  rw [← hq]
  infer_instance

/-- A proper, surjective Chow modification over an affine Noetherian base. -/
theorem exists_modification : Specs.SchemeFoundations.ChowModification.Statement.{u} := by
  intro A _ X f _ _ _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsNoetherian X := ⟨⟩
  obtain ⟨ι, hfin, V, hV, hcover, hgen⟩ := exists_finite_affine_cover_genericPoints X
  have : Finite ι := hfin
  let U : X.Opens := iInf V
  have hU : Dense (U : Set X) := dense_iInf_of_genericPoints V hgen
  let UV (i : ι) : U ≤ V i := iInf_le V i
  have exists_chart (i : ι) :
      ∃ (n : ℕ) (W : (projectiveSpace (Spec A) n).left.Opens) (a : (V i).toScheme ⟶ W),
        IsClosedImmersion a ∧ a ≫ W.ι ≫ (projectiveSpace (Spec A) n).hom = (V i).ι ≫ f := by
    have : IsAffine (V i).toScheme := hV i
    exact affine_chart_embedding A ((V i).ι ≫ f)
  choose n W a ha hbase using exists_chart
  let t (i : ι) := (projectiveSpace (Spec A) (n i)).hom
  let k₀ (i : ι) := X.homOfLE (UV i) ≫ a i ≫ (W i).ι
  have hk₀ (i : ι) : k₀ i ≫ t i = U.ι ≫ f := by simp [k₀, t, hbase]
  obtain ⟨P, s, p, k, hs, hp, hk, hkp⟩ :=
    finite_projective_product A ι n (U.ι ≫ f) k₀ hk₀
  have : IsProper s := isProper_of_classicallyProjective s hs
  let j := pullback.lift U.ι k hk.symm
  have : NoetherianSpace U := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := inferInstance
  let Z := j.image
  let π : Z ⟶ X := j.imageι ≫ pullback.fst f s
  let e : Z ⟶ P := j.imageι ≫ pullback.snd f s
  have hcomm : e ≫ s = π ≫ f := by simp [e, π, pullback.condition]
  have : IsProper π := inferInstance
  have : IsDominant π := ⟨hU.mono (by
    intro x hx
    refine ⟨j.toImage ⟨x, hx⟩, ?_⟩
    have h : j.toImage ≫ π = U.ι := by simp [π, j]
    exact congrArg (fun m : U.toScheme ⟶ X => m ⟨x, hx⟩) h)⟩
  have hπiso : IsIso (π ∣_ U) := graph_image_iso_over_open f s U k hk.symm
  let B (i : ι) := p i ⁻¹ᵁ W i
  have hB : Set.range e ⊆ (iSup B : P.Opens) := by
    rintro _ ⟨z, rfl⟩
    have hx : π z ∈ iSup V := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have : IsProper (t i) := ProperProjectiveSpace.isProper (Spec A) (n i)
    have h := graph_image_preimage_le_chart f s (t i) (p i) (hp i)
      U (V i) (UV i) (W i) (a i) (hbase i) k hk.symm (hkp i)
    exact Opens.mem_iSup.mpr ⟨i, h hi⟩
  have he : IsImmersion e := isImmersion_of_closed_on_cover_of_range e B hB (fun i => by
    have := ha i
    exact graph_image_closed_on_chart f s (t i) (p i) (hp i)
      U (V i) (UV i) (W i) (a i) (hbase i) k hk.symm (hkp i))
  obtain ⟨N, b, hb, hbs⟩ := hs
  have : IsClosedImmersion b := hb
  have : IsImmersion b := inferInstance
  let i := e ≫ b
  have hi : i ≫ (projectiveSpace (Spec A) N).hom = π ≫ f := by
    change (e ≫ b) ≫ _ = _
    exact (Category.assoc e b _).trans
      ((congrArg (fun m : P ⟶ Spec A => e ≫ m) hbs).trans hcomm)
  refine ⟨Z, π, U, N, i, inferInstance, inferInstance, hU, hπiso, inferInstance, hi, ?_⟩
  intro hf
  have : IsProper (i ≫ (projectiveSpace (Spec A) N).hom) := by rw [hi]; infer_instance
  have : IsProper ((projectiveSpace (Spec A) N).hom) := ProperProjectiveSpace.isProper (Spec A) N
  have : IsProper i := IsProper.of_comp i (projectiveSpace (Spec A) N).hom
  exact IsClosedImmersion.of_isPreimmersion i i.isClosedMap.isClosed_range

end

end SchemeFoundations.ChowModification
