import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists
import Mathlib.RingTheory.KrullDimension.Polynomial
import Batteries.Tactic.OpenPrivate
import Mathlib.FieldTheory.PurelyInseparable.Basic
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPatch
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLiftEtale

open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale GeoVolumeTwo.EtaTorsor
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPatch
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsClosedImmersion i] [Surjective i]

def changeFullyFaithful : (change i).FullyFaithful := by
  let F := Scheme.Etale.forget Z
  let G := Scheme.Etale.forget Y
  have h : Nonempty (F ⋙ GeoVolumeTwo.baseChange i).FullyFaithful := by
    apply (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr
    intro A B
    have : Etale (F.obj A).hom := A.prop
    have : Etale (F.obj B).hom := B.prop
    exact (EtaLiftEtale.maps i (F.obj A) (F.obj B)).comp ⟨F.map_injective, F.map_surjective⟩
  exact Functor.FullyFaithful.ofCompFaithful (G := G) h.some

lemma liftObject (T : Y.Etale) :
    ∃ U : Z.Etale, Nonempty ((change i).obj U ≅ T) ∧ (IsFinite T.hom → IsFinite U.hom) := by
  have : Etale ((Scheme.Etale.forget Y).obj T).hom := T.prop
  obtain ⟨V,hV,⟨e⟩,hf⟩ := EtaLiftEtale.objects i ((Scheme.Etale.forget Y).obj T)
  let U : Z.Etale := MorphismProperty.Over.mk ⊤ V.hom hV
  exact ⟨U,⟨(Scheme.Etale.forget Y).preimageIso e⟩,hf⟩

def pointEquiv (U : Z.Etale) (T : Y.Etale) (e : (change i).obj U ≅ T) :
    T.left ≃ U.left :=
  let p := pullback.fst U.hom i
  let E := (Scheme.Etale.forget Y ⋙ Over.forget Y).mapIso e.symm
  Equiv.ofBijective (E.hom ≫ p) ⟨(E.hom ≫ p).isClosedEmbedding.injective,
    (E.hom ≫ p).surjective⟩

lemma pointEquiv_natural {U V : Z.Etale} {T S : Y.Etale}
    (e : (change i).obj U ≅ T) (d : (change i).obj V ≅ S)
    (a : U ⟶ V) (b : T ⟶ S) (w : (change i).map a ≫ d.hom = e.hom ≫ b) (x : T.left) :
    pointEquiv i V S d (b.left x) = a.left (pointEquiv i U T e x) := by
  have hw : b ≫ d.inv = e.inv ≫ (change i).map a := by
    rw [← cancel_mono d.hom, Category.assoc, d.inv_hom_id, Category.comp_id,
      Category.assoc, w, e.inv_hom_id_assoc]
  have h : b.left ≫ d.inv.left ≫ pullback.fst V.hom i =
      e.inv.left ≫ pullback.fst U.hom i ≫ a.left := by
    rw [← Category.assoc]
    change (b ≫ d.inv).left ≫ _ = _
    rw [hw]
    change (e.inv.left ≫ ((change i).map a).left) ≫ _ = _
    simp [change]
  exact congrArg (fun f : T.left ⟶ V.left => f x) h

variable {M : Type u}

lemma liftSheets (D : Sheets Y M) :
    ∃ (C : Sheets Z M) (d : (change i).obj C.G ≅ D.G),
      ∀ (U : Z.Etale) (m : M), (change i).map (C.label U m) ≫ d.hom =
        D.label ((change i).obj U) m := by
  let L := change i
  let H := changeFullyFaithful i
  obtain ⟨T,⟨e⟩,_⟩ := liftObject i D.T
  obtain ⟨G,⟨d⟩,_⟩ := liftObject i D.G
  let t : IsTerminal T := IsTerminal.ofUniqueHom
    (fun U => H.preimage (D.t.from (L.obj U) ≫ e.inv)) (by
      intro U a
      apply H.map_injective
      rw [H.map_preimage, ← cancel_mono e.hom, Category.assoc, e.inv_hom_id,
        Category.comp_id]
      exact D.t.hom_ext _ _)
  let a (m : M) : T ⟶ G := H.preimage (e.hom ≫ D.i m ≫ d.inv)
  have w (m : M) : L.map (a m) ≫ d.hom = e.hom ≫ D.i m := by
    unfold a L
    rw [H.map_preimage, Category.assoc, Category.assoc, d.inv_hom_id, Category.comp_id]
  have nat := fun m => pointEquiv_natural i e d (a m) (D.i m) (w m)
  refine ⟨⟨T,t,G,a,?_,?_⟩,d,?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y,rfl⟩ := (pointEquiv i G D.G d).surjective x
    obtain ⟨m, z,rfl⟩ := Set.mem_iUnion.mp (D.cover.symm ▸ Set.mem_univ y :
      y ∈ ⋃ m, Set.range (D.i m).left)
    exact Set.mem_iUnion.mpr ⟨m,_,(nat m z).symm⟩
  · intro m n x y h
    obtain ⟨x,rfl⟩ := (pointEquiv i T D.T e).surjective x
    obtain ⟨y,rfl⟩ := (pointEquiv i T D.T e).surjective y
    exact D.disjoint m n x y ((pointEquiv i G D.G d).injective
      ((nat m x).trans (h.trans (nat n y).symm)))
  · intro U m
    change L.map (t.from U ≫ a m) ≫ d.hom = D.t.from _ ≫ D.i m
    rw [Functor.map_comp, Category.assoc, w, ← Category.assoc,
      D.t.hom_ext (L.map _ ≫ _) (D.t.from _)]

variable [Group M]

omit [Group M] in
lemma liftShear (L : Z.Etale ⥤ Y.Etale) (H : L.FullyFaithful) [PreservesFiniteLimits L]
    {T : Y.Etale} {U : Z.Etale} (e : L.obj U ≅ T)
    (C : Sheets Z M) (D : Sheets Y M) (d : L.obj C.G ≅ D.G)
    (hd : ∀ (V : Z.Etale) (m : M), L.map (C.label V m) ≫ d.hom = D.label (L.obj V) m)
    (r : M → (T ⟶ T)) (s : M → (U ⟶ U))
    (hs : ∀ m, L.map (s m) ≫ e.hom = e.hom ≫ r m)
    (b : T ⨯ D.G ≅ T ⨯ T) (h : b.hom ≫ prod.fst = prod.fst)
    (k : ∀ m, prod.lift (𝟙 T) (D.label T m) ≫ b.hom ≫ prod.snd = r m) :
    ∃ a : U ⨯ C.G ≅ U ⨯ U, a.hom ≫ prod.fst = prod.fst ∧
      ∀ m, prod.lift (𝟙 U) (C.label U m) ≫ a.hom ≫ prod.snd = s m := by
  let j := PreservesLimitPair.iso L U C.G ≪≫ prod.mapIso e d
  let l := PreservesLimitPair.iso L U U ≪≫ prod.mapIso e e
  let a := H.preimageIso (j ≪≫ b ≪≫ l.symm)
  have w : L.map a.hom ≫ l.hom = j.hom ≫ b.hom := by
    change L.map (H.preimage (j.hom ≫ b.hom ≫ l.inv)) ≫ l.hom = _
    rw [H.map_preimage, Category.assoc, Category.assoc, l.inv_hom_id, Category.comp_id]
  have l₁ : l.hom ≫ prod.fst = L.map prod.fst ≫ e.hom := by simp [l]
  have l₂ : l.hom ≫ prod.snd = L.map prod.snd ≫ e.hom := by simp [l]
  refine ⟨a,H.map_injective ?_,fun m => H.map_injective ?_⟩
  · rw [Functor.map_comp, ← cancel_mono e.hom, Category.assoc, ← l₁, ← Category.assoc,
      w, Category.assoc, h]
    simp [j]
  · let v := prod.lift (𝟙 U) (C.label U m)
    have hv : L.map v ≫ j.hom = e.hom ≫ prod.lift (𝟙 T) (D.label T m) := by
      apply prod.hom_ext
      · simp [j,v]
        rw [← Category.assoc, ← L.map_comp, prod.lift_fst, L.map_id, Category.id_comp]
      · have he : e.hom ≫ D.label T m = D.label (L.obj U) m := by
          unfold Sheets.label
          rw [← Category.assoc, D.t.hom_ext (e.hom ≫ _) (D.t.from _)]
        simp [j,v,he]
        rw [← Category.assoc, ← L.map_comp, prod.lift_snd, hd]
    rw [Functor.map_comp, Functor.map_comp, ← cancel_mono e.hom, hs,
      Category.assoc, Category.assoc, ← l₂, ← Category.assoc (L.map a.hom), w,
      Category.assoc, ← Category.assoc, hv, Category.assoc, k]

/-- Topologically surjective closed immersions lift finite étale torsors,
including the right translations and a specified comparison on restriction. -/
theorem thickening (T : Y.Etale) (r : M → (T ⟶ T)) (ht : SchemeTorsor T r) :
    ∃ (U : Z.Etale) (s : M → (U ⟶ U)), SchemeTorsor U s ∧
      ∃ e : (change i).obj U ≅ T, ∀ m, (change i).map (s m) ≫ e.hom = e.hom ≫ r m := by
  let L := change i
  let H := changeFullyFaithful i
  obtain ⟨U,⟨e⟩,hf⟩ := liftObject i T
  let s (m : M) := H.preimage (e.hom ≫ r m ≫ e.inv)
  have w (m : M) : L.map (s m) ≫ e.hom = e.hom ≫ r m := by
    unfold s L
    rw [H.map_preimage, Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id]
  obtain ⟨fin,sur,⟨one,mul⟩,D,b,h,k⟩ := ht
  obtain ⟨C,d,hd⟩ := liftSheets i D
  have : PreservesFiniteLimits L :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale.{u}) ⊤ i))
  obtain ⟨a,ha,ka⟩ := liftShear L H e C D d hd r s w b h k
  refine ⟨U,s,⟨hf fin,?_,⟨?_,?_⟩,C,a,ha,ka⟩,e,w⟩
  · have eq : e.inv.left ≫ pullback.fst U.hom i ≫ U.hom = T.hom ≫ i := by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ i) (MorphismProperty.Over.w e.inv)
    have : Surjective ((e.inv.left ≫ pullback.fst U.hom i) ≫ U.hom) := by
      rw [Category.assoc, eq]
      infer_instance
    exact Surjective.of_comp (e.inv.left ≫ pullback.fst U.hom i) U.hom
  · apply H.map_injective
    change L.map (s 1) = L.map (𝟙 U)
    rw [← cancel_mono e.hom, w, one, L.map_id, Category.comp_id, Category.id_comp]
  · intro m n
    apply H.map_injective
    change L.map (s (m * n)) = L.map (s m ≫ s n)
    rw [← cancel_mono e.hom, w, mul, L.map_comp, Category.assoc, w, ← Category.assoc (L.map (s m)), w,
      Category.assoc]

section
variable {A B : Scheme.{u}} (f : Y ⟶ Z) (j : A ⟶ B)
  (a : A ⟶ Y) (b : B ⟶ Z) [IsClosedImmersion a] [Surjective a]
  [IsClosedImmersion b] [Surjective b]

/-- A comparison on the smaller closed scheme suffices. Neither the square
nor the two vertical thickenings have to be cartesian base changes. -/
lemma extendAcrossSquare (w : a ≫ f = j ≫ b)
    (T : Y.Etale) (r : M → (T ⟶ T)) (V : B.Etale) (t : M → (V ⟶ V))
    (ht : SchemeTorsor V t) (d : (change j).obj V ≅ (change a).obj T)
    (hd : ∀ m, (change j).map (t m) ≫ d.hom = d.hom ≫ (change a).map (r m)) :
    ∃ (U : Z.Etale) (s : M → (U ⟶ U)), SchemeTorsor U s ∧
      ∃ e : (change f).obj U ≅ T, ∀ m, (change f).map (s m) ≫ e.hom = e.hom ≫ r m := by
  obtain ⟨U,s,hs,e,he⟩ := thickening b V t ht
  let c : change f ⋙ change a ≅ change b ⋙ change j :=
    (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) a f).symm ≪≫
      MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) j b _ w
  let l := c.app U ≪≫ (change j).mapIso e ≪≫ d
  let H := changeFullyFaithful a
  refine ⟨U,s,hs,H.preimageIso l,fun m => H.map_injective ?_⟩
  have nat : (change a).map ((change f).map (s m)) ≫ c.hom.app U =
      c.hom.app U ≫ (change j).map ((change b).map (s m)) := c.hom.naturality _
  rw [Functor.map_comp, Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
    H.map_preimage]
  change _ ≫ c.hom.app U ≫ (change j).map e.hom ≫ d.hom =
    (c.hom.app U ≫ (change j).map e.hom ≫ d.hom) ≫ _
  rw [← Category.assoc, nat, Category.assoc, ← Category.assoc ((change j).map _),
    ← Functor.map_comp, he, Functor.map_comp, Category.assoc, hd, Category.assoc,
    Category.assoc]

end
open Specs.SchemeFoundations.ReducedClosedSubschemes (reduction reductionι)
open SchemeFoundations.ReducedClosedSubschemes (reduction_properties reduction_universal)

lemma reductionSurjective (X : Scheme.{u}) : Surjective (reductionι X) := by
  obtain ⟨e,h⟩ := (reduction_properties X).2.2
  exact ⟨fun x => ⟨e.symm x, (h _).symm.trans (e.apply_symm_apply x)⟩⟩

lemma reductionSquare (f : Y ⟶ Z) [IsClosedImmersion f] :
    ∃ j : reduction Y ⟶ reduction Z, IsClosedImmersion j ∧
      reductionι Y ≫ f = j ≫ reductionι Z := by
  have : IsReduced (reduction Y) := (reduction_properties Y).1
  have : IsClosedImmersion (reductionι Y) := (reduction_properties Y).2.1
  have : IsClosedImmersion (reductionι Z) := (reduction_properties Z).2.1
  obtain ⟨j,hj,_⟩ := reduction_universal (reductionι Y ≫ f)
  have : IsClosedImmersion (j ≫ reductionι Z) := hj.symm ▸ inferInstanceAs
    (IsClosedImmersion (reductionι Y ≫ f))
  exact ⟨j,IsClosedImmersion.of_comp j (reductionι Z),hj.symm⟩

open TopologicalSpace

/-- On a Noetherian curve the closed pieces meet in only finitely many points.
This also covers isolated points and the empty scheme. -/
lemma finiteBoundary {X : Type u} [TopologicalSpace X] [T0Space X] [NoetherianSpace X]
    (dim : topologicalKrullDim X ≤ 1) {S : Set X} (hs : IsClosed S) :
    (S ∩ closure Sᶜ).Finite ∧ ∀ x ∈ S ∩ closure Sᶜ, IsClosed {x} := by
  let D := {C ∈ irreducibleComponents X | ¬ C ⊆ S}
  have sub : D ⊆ irreducibleComponents X := fun _ h => h.1
  have fin := NoetherianSpace.finite_irreducibleComponents.subset sub
  have cl : IsClosed (⋃₀ D) := by
    rw [Set.sUnion_eq_biUnion]
    exact fin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents C (sub hC)
  have bound : closure Sᶜ ⊆ ⋃₀ D := by
    apply closure_minimal _ cl
    intro x hx
    exact ⟨irreducibleComponent x,⟨irreducibleComponent_mem_irreducibleComponents x,
      fun h => hx (h (mem_irreducibleComponent))⟩,mem_irreducibleComponent⟩
  obtain ⟨F,hF,hc,hi,h⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (hs.inter (isClosed_closure (s := Sᶜ)))
  rw [h]
  have small : ∀ t ∈ F, Set.Subsingleton t := by
    intro t ht
    have inc : t ⊆ S ∩ closure Sᶜ := h.symm ▸ Set.subset_sUnion_of_mem ht
    obtain ⟨C,hC,htC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible t (hi t ht)
    let U : IrreducibleCloseds X := ⟨t,hi t ht,hc t ht⟩
    let V : IrreducibleCloseds X := ⟨C,hC.1,isClosed_of_mem_irreducibleComponents C hC⟩
    have lt : U < V := by
      refine lt_of_le_not_ge htC fun hh => ?_
      have hh' : C ⊆ t := hh
      have hd := mem_of_subset_sUnion_irreducibleComponents C hC D fin sub
        (fun _ hx => bound (inc (hh' hx)).2)
      exact hd.2 (fun _ hx => (inc (hh' hx)).1)
    have eq (x : X) (hx : x ∈ t) : closure ({x} : Set X) = t := by
      let W : IrreducibleCloseds X := ⟨closure {x},isIrreducible_singleton.closure,isClosed_closure⟩
      have le : W ≤ U := closure_minimal (Set.singleton_subset_iff.mpr hx) (hc t ht)
      have hv : Order.height V ≤ 1 := WithBot.coe_le_coe.mp
        ((Order.height_le_krullDim V).trans dim)
      have e : W = U := le.eq_or_lt.resolve_right fun l =>
        (not_lt_of_ge hv) (Order.one_lt_height_iff.mpr ⟨U,W,l,lt⟩)
      exact congrArg IrreducibleCloseds.carrier e
    exact fun x hx y hy =>
      (inseparable_iff_closure_eq.mpr ((eq x hx).trans (eq y hy).symm)).eq
  refine ⟨hF.sUnion fun t ht => (small t ht).finite, ?_⟩
  rintro x ⟨t,ht,hx⟩
  rw [← (small t ht).eq_singleton_of_mem hx]
  exact hc t ht

lemma sepClosedResidue (k : Type u) [Field k] [IsSepClosed k]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : Z) (hx : IsClosed {x}) :
    IsSepClosed (Z.residueField x) := by
  have : IsClosedImmersion (Z.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  let q := Z.fromSpecResidueField x ≫ p
  have hf : IsFinite q := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let f : CommRingCat.of k ⟶ Z.residueField x := (Scheme.Spec.preimage q).unop
  have he : Spec.map f = q := Scheme.Spec.map_preimage q
  let := f.hom.toAlgebra
  have : Module.Finite k (Z.residueField x) :=
    (IsFinite.SpecMap_iff f).mp (he.symm ▸ hf)
  exact Algebra.IsAlgebraic.isSepClosed (F := k)

/-- No reducedness is needed on a discrete intersection. Each singleton
open is a thickening of its residue field, so a residue point lifts. -/
lemma sectionOverDiscrete (k : Type u) [Field k] [IsSepClosed k]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] [DiscreteTopology Z]
    (g : Y ⟶ Z) [Etale g] [Surjective g] :
    ∃ s : Z ⟶ Y, s ≫ g = 𝟙 Z := by
  let W (x : Z) : Z.Opens := ⟨{x}, isOpen_discrete _⟩
  have val (x : Z) (y : (W x).toScheme) : (W x).ι y = x := y.2
  have localSection (x : Z) : ∃ s : (W x).toScheme ⟶ Y, s ≫ g = (W x).ι := by
    let U := (W x).toScheme
    let y : U := ⟨x,rfl⟩
    have hy (z : U) : y = z :=
      (W x).ι.isOpenEmbedding.injective ((val x y).trans (val x z).symm)
    have hc : IsClosed {y} := by
      rw [Set.eq_univ_of_forall (s := {y}) fun z => (hy z).symm]
      exact isClosed_univ
    have : IsSepClosed (U.residueField y) := sepClosedResidue k ((W x).ι ≫ p) y hc
    let a := U.fromSpecResidueField y
    have : IsClosedImmersion a := isClosed_singleton_iff_isClosedImmersion.mp hc
    have : Surjective a := ⟨fun z => ⟨default,(U.fromSpecResidueField_apply y _).trans (hy z)⟩⟩
    obtain ⟨z,hz⟩ := g.surjective ((a ≫ (W x).ι) default)
    obtain ⟨l,hl,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (Ω := U.residueField y) g (a ≫ (W x).ι) z hz
    obtain ⟨s,_,hs⟩ := EtaLiftEtale.liftSquare a g l (W x).ι hl
    exact ⟨s,hs⟩
  choose s hs using localSection
  have hc : IsOpenCover W :=
    .mk (top_unique fun x _ => Opens.mem_iSup.mpr ⟨x,rfl⟩)
  let C := Z.openCoverOfIsOpenCover W hc
  have compat (x y : Z) : pullback.fst (W x).ι (W y).ι ≫ s x =
      pullback.snd (W x).ι (W y).ι ≫ s y := by
    by_cases h : x = y
    · subst y
      exact congrArg (· ≫ s x) ((cancel_mono (W x).ι).mp pullback.condition)
    · have : IsEmpty (pullback (W x).ι (W y).ι : Scheme.{u}) := by
        refine ⟨fun z => h ?_⟩
        have hw := congrArg (fun f : pullback (W x).ι (W y).ι ⟶ Z => f z)
          (pullback.condition (f := (W x).ι) (g := (W y).ι))
        exact (val x _).symm.trans (hw.trans (val y _))
      apply Scheme.hom_ext_of_forall
      intro z
      exact isEmptyElim z
  let t := C.glueMorphisms s compat
  refine ⟨t,?_⟩
  apply C.hom_ext
  intro x
  have fac : C.f x ≫ t = s x := C.ι_glueMorphisms s compat x
  rw [← Category.assoc,fac,Category.comp_id]
  exact hs x

/-- The scheme-theoretic intersection can have nilpotents. Its underlying
space embeds into the finite set of closed boundary points. -/
lemma discreteIntersection {B : Scheme.{u}} [NoetherianSpace Z]
    (dim : topologicalKrullDim Z ≤ 1)
    (f : Y ⟶ Z) [IsClosedImmersion f] (j : B ⟶ Z) [IsClosedImmersion j]
    (hj : Set.range j ⊆ closure (Set.range f)ᶜ) :
    Finite (pullback f j : Scheme.{u}) ∧ DiscreteTopology (pullback f j : Scheme.{u}) := by
  let q := pullback.fst f j ≫ f
  have inj := q.isClosedEmbedding.injective
  obtain ⟨hfin,hcl⟩ := finiteBoundary dim f.isClosedEmbedding.isClosed_range
  have mem (x : (pullback f j : Scheme.{u})) :
      q x ∈ Set.range f ∩ closure (Set.range f)ᶜ := by
    refine ⟨⟨_,rfl⟩,hj ?_⟩
    unfold q
    rw [pullback.condition]
    exact ⟨_,rfl⟩
  have : Finite (pullback f j : Scheme.{u}) :=
    (Set.finite_range_iff inj).mp (hfin.subset (Set.range_subset_iff.mpr mem))
  have : T1Space (pullback f j : Scheme.{u}) := by
    constructor
    intro x
    have eq : q ⁻¹' {q x} = {x} := Set.ext fun _ => inj.eq_iff
    rw [← eq]
    exact (hcl _ (mem x)).preimage q.continuous
  exact ⟨inferInstance,inferInstance⟩

lemma intersectionSection {B : Scheme.{u}} [NoetherianSpace Z]
    (k : Type u) [Field k] [IsSepClosed k]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] (dim : topologicalKrullDim Z ≤ 1)
    (f : Y ⟶ Z) [IsClosedImmersion f] (j : B ⟶ Z) [IsClosedImmersion j]
    (hj : Set.range j ⊆ closure (Set.range f)ᶜ)
    (T : Y.Etale) (r : M → (T ⟶ T)) (h : SchemeTorsor T r) :
    ∃ s : pullback f j ⟶ T.left, s ≫ T.hom = pullback.fst f j := by
  have := (discreteIntersection dim f j hj).2
  have : Etale T.hom := T.prop
  have : Surjective T.hom := h.2.1
  let a := pullback.fst f j
  obtain ⟨s,hs⟩ := sectionOverDiscrete k (a ≫ f ≫ p) (pullback.snd T.hom a)
  refine ⟨s ≫ pullback.fst T.hom a,?_⟩
  rw [Category.assoc,pullback.condition,← Category.assoc,hs,Category.id_comp]

/-- Choose the reduced complementary closure, with the gluing section
specified on the full fibre product. -/
lemma complementaryPiece [NoetherianSpace Z]
    (k : Type u) [Field k] [IsSepClosed k]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] (dim : topologicalKrullDim Z ≤ 1)
    (f : Y ⟶ Z) [IsClosedImmersion f]
    (T : Y.Etale) (r : M → (T ⟶ T)) (h : SchemeTorsor T r) :
    ∃ (B : Scheme.{u}) (j : B ⟶ Z), IsReduced B ∧ IsClosedImmersion j ∧
      Set.range j = closure (Set.range f)ᶜ ∧ Set.range f ∪ Set.range j = Set.univ ∧
      Finite (pullback f j : Scheme.{u}) ∧ DiscreteTopology (pullback f j : Scheme.{u}) ∧
      ∃ s : pullback f j ⟶ T.left, s ≫ T.hom = pullback.fst f j := by
  let W : Closeds Z := ⟨closure (Set.range f)ᶜ,isClosed_closure⟩
  let j := Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedImmersion Z W
  obtain ⟨hr,hj,he,_⟩ := SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure Z W
  have eq : Set.range j = closure (Set.range f)ᶜ := he
  have : IsClosedImmersion j := hj
  obtain ⟨fin,dis⟩ := discreteIntersection dim f j eq.le
  refine ⟨_,j,hr,hj,eq,?_,fin,dis,intersectionSection k p dim f j eq.le T r h⟩
  rw [eq]
  exact Set.eq_univ_of_forall fun x => or_iff_not_imp_left.mpr fun hx =>
    subset_closure (show x ∈ (Set.range f)ᶜ from hx)

open Specs.SchemeFoundations.RelativeProjectiveSpace
open private chartToSpec projectiveLine_proper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineDegreeAndTwists

attribute [local instance] specializationOrder in
lemma dim_le_of_quasiFinite (f : Y ⟶ Z) [LocallyQuasiFinite f] :
    topologicalKrullDim Y ≤ topologicalKrullDim Z := by
  rw [topologicalKrullDim, topologicalKrullDim,
    Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
    Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
  apply Order.krullDim_le_of_strictMono f
  intro x y h
  have sp : y ⤳ x := h.le
  refine lt_of_le_of_ne (sp.map f.continuous) ?_
  intro he
  let F := f ⁻¹' {f y}
  have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton _)
  have eq : (⟨y,rfl⟩ : F) = ⟨x,he⟩ :=
    specializes_iff_eq.mp ((subtype_specializes_iff _ _).mpr sp)
  exact h.ne (congrArg Subtype.val eq.symm)

lemma lineDim (k : Type u) [Field k] :
    topologicalKrullDim (projectiveSpace (Spec (.of k)) 1).left ≤ 1 := by
  let C := Classical.choice (SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of k)) 1)
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun L => ?_
  obtain ⟨x,hx⟩ := L.head.isIrreducible.nonempty
  have hu : x ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hu
  let U := C.opens i
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding (Subtype.val : U → _) U.isOpenEmbedding'
  have meet (j : Fin (L.length + 1)) :
      ((Subtype.val : U → _) ⁻¹' (L j : Set _)).Nonempty := ⟨⟨x,hi⟩,L.head_le j hx⟩
  let l := LTSeries.mk L.length (fun j => e.symm ⟨L j,meet j⟩)
    (fun _ _ h => e.symm.strictMono (L.strictMono h))
  refine (Order.LTSeries.length_le_krullDim l).trans ?_
  change topologicalKrullDim U ≤ 1
  let a := chartToSpec C i
  rw [a.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq a.hom]
  change topologicalKrullDim (PrimeSpectrum (MvPolynomial (ULift.{u} (CoordinateIndices i)) k)) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

lemma finiteLineProperties (k : Type u) [Field k]
    (p : Z ⟶ (projectiveSpace (Spec (.of k)) 1).left) [IsFinite p] :
    LocallyOfFiniteType (p ≫ (projectiveSpace (Spec (.of k)) 1).hom) ∧
    NoetherianSpace Z ∧ topologicalKrullDim Z ≤ 1 := by
  let q := (projectiveSpace (Spec (.of k)) 1).hom
  have : IsProper q := projectiveLine_proper
  have : AlgebraicGeometry.IsNoetherian Z :=
    by
      have := LocallyOfFiniteType.isLocallyNoetherian (p ≫ q)
      have := QuasiCompact.compactSpace_of_compactSpace (p ≫ q)
      exact AlgebraicGeometry.IsNoetherian.mk
  exact ⟨inferInstanceAs (LocallyOfFiniteType (p ≫ q)), inferInstance,
    (dim_le_of_quasiFinite p).trans (lineDim k)⟩

lemma finiteLinePieces (k : Type u) [Field k] [IsSepClosed k]
    (p : Z ⟶ (projectiveSpace (Spec (.of k)) 1).left) [IsFinite p]
    (f : Y ⟶ Z) [IsClosedImmersion f]
    (T : Y.Etale) (r : M → (T ⟶ T)) (h : SchemeTorsor T r) :
    ∃ (B : Scheme.{u}) (j : B ⟶ Z), IsReduced B ∧ IsClosedImmersion j ∧
      Set.range f ∪ Set.range j = Set.univ ∧
      ∃ s : pullback f j ⟶ T.left, s ≫ T.hom = pullback.fst f j := by
  obtain ⟨ft,noeth,dim⟩ := finiteLineProperties k p
  obtain ⟨B,j,hr,hj,_,cov,_,_,s,hs⟩ :=
    complementaryPiece k (p ≫ (projectiveSpace (Spec (.of k)) 1).hom) dim f T r h
  exact ⟨B,j,hr,hj,cov,s,hs⟩
open Opposite
abbrev Pre (Z : Scheme.{u}) := Z.Etaleᵒᵖ ⥤ Type u

def pairs (P Q : Pre Z) : Pre Z where
  obj U := P.obj U × Q.obj U
  map f := ↾fun x => (P.map f x.1, Q.map f x.2)
  map_id U := by ext x <;> simp
  map_comp f g := by ext x <;> simp

variable {P Q R S : Pre Z}

def mapPairs (a : P ⟶ R) (b : Q ⟶ S) : pairs P Q ⟶ pairs R S where
  app U := ↾fun x => (a.app U x.1, b.app U x.2)
  naturality U V f := by
    ext x
    change (a.app V (P.map f x.1), b.app V (Q.map f x.2)) = (R.map f (a.app U x.1), S.map f (b.app U x.2))
    exact Prod.ext (a.naturality_apply f x.1) (b.naturality_apply f x.2)

lemma pairsSheaf (hp : Presheaf.IsSheaf Z.smallEtaleTopology P)
    (hq : Presheaf.IsSheaf Z.smallEtaleTopology Q) :
    Presheaf.IsSheaf Z.smallEtaleTopology (pairs P Q) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U A ha t ht
  let a : Presieve.FamilyOfElements P A.arrows := fun _ f hf => (t f hf).1
  let b : Presieve.FamilyOfElements Q A.arrows := fun _ f hf => (t f hf).2
  obtain ⟨x,hx,ux⟩ := hp.isSheafFor A ha a (fun _ _ _ g l _ _ h k e =>
    congrArg Prod.fst (ht g l h k e))
  obtain ⟨y,hy,uy⟩ := hq.isSheafFor A ha b (fun _ _ _ g l _ _ h k e =>
    congrArg Prod.snd (ht g l h k e))
  refine ⟨(x,y),fun _ f hf => Prod.ext (hx f hf) (hy f hf), fun z hz => ?_⟩
  exact Prod.ext (ux z.1 fun _ f hf => congrArg Prod.fst (hz f hf))
    (uy z.2 fun _ f hf => congrArg Prod.snd (hz f hf))

lemma pairsW (a : P ⟶ R) (b : Q ⟶ S)
    (ha : Z.smallEtaleTopology.W a) (hb : Z.smallEtaleTopology.W b) :
    Z.smallEtaleTopology.W (mapPairs a b) := by
  let J := Z.smallEtaleTopology
  obtain ⟨ia,sa⟩ := (J.W_iff_isLocallyBijective a).mp ha
  obtain ⟨ib,sb⟩ := (J.W_iff_isLocallyBijective b).mp hb
  rw [J.W_iff_isLocallyBijective]
  constructor
  · constructor
    intro U x y h
    change (a.app U x.1, b.app U x.2) = (a.app U y.1, b.app U y.2) at h
    refine J.superset_covering ?_ (J.intersection_covering
      (Presheaf.equalizerSieve_mem J a x.1 y.1 (congrArg Prod.fst h))
      (Presheaf.equalizerSieve_mem J b x.2 y.2 (congrArg Prod.snd h)))
    exact fun _ _ h => Prod.ext h.1 h.2
  · constructor
    intro U z
    refine J.superset_covering ?_ (J.intersection_covering
      (Presheaf.imageSieve_mem J a z.1) (Presheaf.imageSieve_mem J b z.2))
    rintro V f ⟨⟨x,hx⟩,y,hy⟩
    exact ⟨(x,y),Prod.ext hx hy⟩

def compareW {A : Pre Z} (a : A ⟶ P) (b : A ⟶ Q)
    (ha : Z.smallEtaleTopology.W a) (hb : Z.smallEtaleTopology.W b)
    (hp : Presheaf.IsSheaf Z.smallEtaleTopology P)
    (hq : Presheaf.IsSheaf Z.smallEtaleTopology Q) :
    {e : P ≅ Q // a ≫ e.hom = b} := by
  let f := (ha Q hq).surjective b |>.choose
  let g := (hb P hp).surjective a |>.choose
  have hf : a ≫ f = b := ((ha Q hq).surjective b).choose_spec
  have hg : b ≫ g = a := ((hb P hp).surjective a).choose_spec
  refine ⟨⟨f,g,(ha P hp).injective ?_,(hb Q hq).injective ?_⟩,hf⟩
  · change a ≫ f ≫ g = a ≫ 𝟙 _
    rw [← Category.assoc,hf,hg,Category.comp_id]
  · change b ≫ g ≫ f = b ≫ 𝟙 _
    rw [← Category.assoc,hg,hf,Category.comp_id]

lemma coverAt {U : Z.Etale} {A : Sieve U}
    (h : ∀ x : U.left, ∃ (V : Z.Etale) (f : V ⟶ U), A f ∧ x ∈ Set.range f.left) :
    A ∈ Z.smallEtaleTopology U := by
  choose V f hf hc using h
  refine Z.smallEtaleTopology.superset_covering ?_
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hc x⟩))
  rw [Sieve.ofArrows,Sieve.generate_le_iff,Presieve.ofArrows_le_iff]
  exact hf

abbrev K (Z : Scheme.{u}) (M : Type u) : Pre Z := (Functor.const Z.Etaleᵒᵖ).obj M

omit [Group M] in
def labels (D : Sheets Z M) : K Z M ⟶ yoneda.obj D.G where
  app U := ↾fun m => D.label U.unop m
  naturality U V f := by
    ext m
    change D.label V.unop m = f.unop ≫ D.label U.unop m
    unfold Sheets.label
    rw [← Category.assoc,D.t.hom_ext (f.unop ≫ _) (D.t.from _)]

omit [Group M] in
lemma labelsW (D : Sheets Z M) : Z.smallEtaleTopology.W (labels D) := by
  let J := Z.smallEtaleTopology
  rw [J.W_iff_isLocallyBijective]
  constructor
  · constructor
    intro U a b h
    apply coverAt
    intro x
    have e : a = b := D.disjoint a b _ _
      (congrArg (fun l : U.unop ⟶ D.G => l.left x) h)
    subst b
    exact ⟨_,𝟙 _,rfl,x,rfl⟩
  · constructor
    intro U s
    change U ⟶ D.G at s
    refine J.superset_covering ?_ (J.pullback_stable s
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff D.i).mpr D.cover))
    rintro V g ⟨W,l,r,⟨m⟩,e⟩
    exact ⟨m,(congrArg (fun k => k ≫ D.i m) (D.t.hom_ext _ l)).trans e⟩

def shear (r : M → (P ⟶ P)) : pairs P (K Z M) ⟶ pairs P P where
  app U := ↾fun x => (x.1,(r x.2).app U x.1)
  naturality U V f := by
    ext x
    change (P.map f x.1,(r x.2).app V (P.map f x.1)) =
      (P.map f x.1,P.map f ((r x.2).app U x.1))
    exact Prod.ext rfl ((r x.2).naturality_apply _ _)

omit [Group M] in
lemma shearW (r : M → (P ⟶ P))
    (free : ∀ (U : Z.Etale) (_ : U.left) (x : P.obj (op U)) (a b : M),
      (r a).app _ x = (r b).app _ x → a = b)
    (trans : ∀ (U : Z.Etale) (x y : P.obj (op U)) (z : U.left),
      ∃ (V : Z.Etale) (f : V ⟶ U), z ∈ Set.range f.left ∧
        ∃ m, (r m).app _ (P.map f.op x) = P.map f.op y) :
    Z.smallEtaleTopology.W (shear r) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · constructor
    rintro U ⟨x,a⟩ ⟨y,b⟩ h
    change (x,(r a).app U x) = (y,(r b).app U y) at h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    apply coverAt
    intro z
    obtain rfl := free U.unop z x a b h
    exact ⟨_,𝟙 _,rfl,z,rfl⟩
  · constructor
    rintro U ⟨x,y⟩
    apply coverAt
    intro z
    obtain ⟨V,f,h,m,e⟩ := trans U x y z
    exact ⟨V,f,⟨(P.map f.op x,m),Prod.ext rfl e⟩,h⟩

def first (P Q : Pre Z) : pairs P Q ⟶ P where
  app _ := ↾Prod.fst
  naturality _ _ _ := rfl

lemma sheafTorsorOfW [Z.smallEtaleTopology.Subcanonical] (D : Sheets Z M)
    (F : SetSheaf Z) (a : P ⟶ F.obj) (ha : Z.smallEtaleTopology.W a)
    (r : M → (P ⟶ P)) (s : M → (F ⟶ F)) (laws : RightLaws s)
    (eq : ∀ m, r m ≫ a = a ≫ (s m).hom)
    (cov : ∀ x : Z, ∃ (U : Z.Etale) (y : U.left), U.hom y = x ∧ Nonempty (P.obj (op U)))
    (hw : Z.smallEtaleTopology.W (shear r)) : SheafTorsor F s := by
  let A := mapPairs a (labels D)
  let B := shear r ≫ mapPairs a a
  have hA := pairsW a (labels D) ha (labelsW D)
  have hB := Z.smallEtaleTopology.W.comp_mem _ _ hw (pairsW a a ha ha)
  let E := compareW A B hA hB (pairsSheaf F.property ((rep Z).obj D.G).property)
    (pairsSheaf F.property F.property)
  let e := E.val
  have w : A ≫ e.hom = B := E.property
  have fst : e.hom ≫ first _ _ = first _ _ := by
    apply (hA F.obj F.property).injective
    change A ≫ e.hom ≫ first _ _ = A ≫ first _ _
    rw [← Category.assoc,w]
    rfl
  have invfst : e.inv ≫ first _ _ = first _ _ := by
    rw [← cancel_epi e.hom, e.hom_inv_id_assoc, fst]
  let orb (U : Z.Etale) (x : F.obj.obj (op U)) : (U ⟶ D.G) ≃ F.obj.obj (op U) :=
    { toFun := fun g => (e.hom.app (op U) (x,g)).2
      invFun := fun y => (e.inv.app (op U) (x,y)).2
      left_inv := fun g => by
        have h : (e.hom.app (op U) (x,g)).1 = x :=
          congrArg (fun l => l.app (op U) (x,g)) fst
        change (e.inv.app (op U) (x,(e.hom.app (op U) (x,g)).2)).2 = g
        have t : (x,(e.hom.app (op U) (x,g)).2) = e.hom.app (op U) (x,g) := Prod.ext h.symm rfl
        rw [t]
        exact congrArg (fun l => (l.app (op U) (x,g)).2) e.hom_inv_id
      right_inv := fun y => by
        have h : (e.inv.app (op U) (x,y)).1 = x :=
          congrArg (fun l => l.app (op U) (x,y)) invfst
        change (e.hom.app (op U) (x,(e.inv.app (op U) (x,y)).2)).2 = y
        have t : (x,(e.inv.app (op U) (x,y)).2) = e.inv.app (op U) (x,y) := Prod.ext h.symm rfl
        rw [t]
        exact congrArg (fun l => (l.app (op U) (x,y)).2) e.inv_hom_id }
  refine ⟨laws,?_,D,orb,?_,?_⟩
  · intro x
    obtain ⟨U,y,h,⟨z⟩⟩ := cov x
    exact ⟨U,y,h,⟨a.app _ z⟩⟩
  · intro U x m
    let g : F.obj ⟶ pairs F.obj (yoneda.obj D.G) :=
      { app := fun V => ↾fun z => (z,D.label V.unop m)
        naturality := by
          intro V W f
          ext z
          change (F.obj.map f z, D.label W.unop m) = (F.obj.map f z, f.unop ≫ D.label V.unop m)
          exact Prod.ext rfl (congrArg (fun l => l m) ((labels D).naturality f)) }
    let snd : pairs F.obj F.obj ⟶ F.obj := { app := fun _ => ↾Prod.snd, naturality := by intros; rfl }
    have t : g ≫ e.hom ≫ snd = (s m).hom := by
      apply (ha F.obj F.property).injective
      change a ≫ g ≫ e.hom ≫ snd = a ≫ (s m).hom
      rw [← eq]
      ext V z
      exact congrArg (fun l => (l.app V (z,m)).2) w
    exact congrArg (fun l => l.app (op U) x) t
  · intro U V f x g
    exact congrArg (fun l => (l (x,g)).2) (e.hom.naturality f.op)

/-- Sheafify the local data, retaining the equivariant projection along f. -/
lemma realize [Z.smallEtaleTopology.Subcanonical] [Finite M] {Y : Scheme.{u}}
    [Y.smallEtaleTopology.Subcanonical] (f : Y ⟶ Z)
    (cf : (change f).IsContinuous Z.smallEtaleTopology Y.smallEtaleTopology)
    (cl : Specs.GeoVolumeTwo.EtaTorsor.classification.{u}) (D : Sheets Z M)
    (T : Y.Etale) (r : M → (T ⟶ T))
    (s : M → (P ⟶ P)) (laws : RightLaws s)
    (cov : ∀ x : Z, ∃ (U : Z.Etale) (y : U.left), U.hom y = x ∧ Nonempty (P.obj (op U)))
    (hw : Z.smallEtaleTopology.W (shear s))
    (a : P ⟶ (change f).op ⋙ yoneda.obj T)
    (ha : ∀ m, s m ≫ a = a ≫ Functor.whiskerLeft (change f).op (yoneda.map (r m))) :
    ∃ (U : Z.Etale) (t : M → (U ⟶ U)), SchemeTorsor U t ∧
      ∃ d : (change f).obj U ⟶ T, ∀ m, (change f).map (t m) ≫ d = d ≫ r m := by
  let J := Z.smallEtaleTopology
  let L := presheafToSheaf J (Type u)
  let F := L.obj P
  let b := toSheafify J P
  let v (m : M) := L.map (s m)
  have hv : RightLaws v := by
    refine ⟨?_,fun m n => ?_⟩
    · exact (congrArg L.map laws.1).trans (L.map_id _)
    · exact (congrArg L.map (laws.2 m n)).trans (L.map_comp _ _)
  have w (m) : s m ≫ b = b ≫ (v m).hom := toSheafify_naturality J _
  have hb : J.W b := J.W_toSheafify _
  have tors := sheafTorsorOfW D F b hb s v hv w cov hw
  obtain ⟨U,t,ht,e,he⟩ := (cl Z M F v).mp tors
  let Q := (change f).op ⋙ yoneda.obj T
  have hQ : Presheaf.IsSheaf J Q :=
    (((change f).sheafPushforwardContinuous (Type u) _ _).obj ((rep Y).obj T)).property
  obtain ⟨l,hl⟩ := (hb Q hQ).surjective a
  change b ≫ l = a at hl
  let q (m : M) := Functor.whiskerLeft (change f).op (yoneda.map (r m))
  have wl (m) : (v m).hom ≫ l = l ≫ q m := by
    apply (hb Q hQ).injective
    change b ≫ (v m).hom ≫ l = b ≫ l ≫ q m
    rw [← Category.assoc, ← w,Category.assoc,hl,← Category.assoc,hl,ha]
  let d : yoneda.obj U ⟶ Q := e.hom.hom ≫ l
  have wd (m) : yoneda.map (t m) ≫ d = d ≫ q m := by
    have h : yoneda.map (t m) ≫ e.hom.hom = e.hom.hom ≫ (v m).hom :=
      congrArg (fun z => z.hom) (he m)
    unfold d
    rw [← Category.assoc,h,Category.assoc,wl,Category.assoc]
  refine ⟨U,t,ht,d.app (op U) (𝟙 U),fun m => ?_⟩
  have n : d.app (op U) (t m ≫ 𝟙 U) =
      (change f).map (t m) ≫ d.app (op U) (𝟙 U) := d.naturality_apply (t m).op (𝟙 U)
  have h : d.app (op U) (𝟙 U ≫ t m) = d.app (op U) (𝟙 U) ≫ r m :=
    congrArg (fun l => l.app (op U) (𝟙 U)) (wd m)
  rw [← n, ← h, Category.comp_id, Category.id_comp]
end GeoVolumeTwo.EtaPatch
end
open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale GeoVolumeTwo.EtaTorsor Opposite
noncomputable section
namespace GeoVolumeTwo.EtaPatch
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {Y Z B X : Scheme.{u}} {M : Type u} [Group M]

abbrev unitObj (Z : Scheme.{u}) := Scheme.Etale.mk (𝟙 Z)

omit [Group M] in
lemma labelOpen (D : Sheets Z M) {U : Z.Etale} (g : U ⟶ D.G) (x : U.left) :
    ∃ (W : U.left.Opens) (m : M), x ∈ W ∧
      ∀ (V : Z.Etale) (l : V ⟶ U), Set.range l.left ⊆ W → l ≫ g = D.label V m := by
  let I := unitObj Z
  let p : D.T ⟶ I := MorphismProperty.Over.homMk D.T.hom (Category.comp_id _)
  obtain ⟨m,y,hy⟩ := Set.mem_iUnion.mp (D.cover.symm ▸ Set.mem_univ (g.left x) :
    g.left x ∈ ⋃ m, Set.range (D.i m).left)
  let a : Z ⟶ D.G.left := (D.label I m).left
  have ha : a ≫ D.G.hom = 𝟙 Z := MorphismProperty.Over.w (D.label I m)
  have : Etale D.G.hom := D.G.prop
  have : IsOpenImmersion a := EtaLocSys.sectionOpen _ _ ha
  refine ⟨g.left ⁻¹ᵁ a.opensRange,m,?_,?_⟩
  · have he : D.T.hom ≫ a = (D.i m).left := by
      change (p ≫ D.label I m).left = _
      rw [label_comp]
      unfold Sheets.label
      rw [D.t.hom_ext (D.t.from _) (𝟙 _),Category.id_comp]
    exact ⟨D.T.hom y,(congrArg (fun l : D.T.left ⟶ D.G.left => l y) he).trans hy⟩
  · intro V l hl
    let b : V ⟶ I := MorphismProperty.Over.homMk V.hom (Category.comp_id _)
    rw [← label_comp D b m]
    apply MorphismProperty.Over.Hom.ext
    have h := EtaLocSys.sectionThrough D.G.hom a ha (l ≫ g).left (by
      rintro _ ⟨z,rfl⟩
      exact hl ⟨z,rfl⟩)
    rw [← Category.assoc, MorphismProperty.Over.w] at h
    exact h.symm

variable {T : Y.Etale} {r : M → (T ⟶ T)}

lemma uniqueTranslate (h : SchemeTorsor T r) {U : Y.Etale} (a : U ⟶ T)
    (x : U.left) {m n : M} (e : a ≫ r m = a ≫ r n) : m = n := by
  obtain ⟨_,_,_,D,b,hb,k⟩ := h
  have eq : D.label U m = D.label U n := (orbit b hb a).injective (by
    rw [orbit_label D b hb r k,orbit_label D b hb r k,e])
  exact D.disjoint m n _ _ (congrArg (fun l : U ⟶ D.G => l.left x) eq)

lemma localTranslate (h : SchemeTorsor T r) {U : Y.Etale} (a b : U ⟶ T) (x : U.left) :
    ∃ (W : U.left.Opens) (m : M), x ∈ W ∧
      ∀ (V : Y.Etale) (l : V ⟶ U), Set.range l.left ⊆ W → l ≫ a ≫ r m = l ≫ b := by
  obtain ⟨_,_,_,D,e,he,k⟩ := h
  obtain ⟨g,rfl⟩ := (orbit e he a).surjective b
  obtain ⟨W,m,hx,hw⟩ := labelOpen D g x
  refine ⟨W,m,hx,fun V l hl => ?_⟩
  rw [← orbit_nat,hw V l hl,orbit_label D e he r k,Category.assoc]

abbrev smaller (U : Z.Etale) (W : U.left.Opens) : Z.Etale :=
  have : Etale U.hom := U.prop
  Scheme.Etale.mk (W.ι ≫ U.hom)

abbrev incl (U : Z.Etale) (W : U.left.Opens) : smaller U W ⟶ U :=
  MorphismProperty.Over.homMk W.ι rfl

lemma equivariantIso [Y.smallEtaleTopology.Subcanonical]
    {V : Y.Etale} {s : M → (V ⟶ V)} (hs : SchemeTorsor V s)
    (hr : SchemeTorsor T r) (d : V ⟶ T) (hd : ∀ m, s m ≫ d = d ≫ r m) :
    IsIso d := by
  have inj {U : Y.Etale} {a b : U ⟶ V} (e : a ≫ d = b ≫ d) : a = b := by
    apply MorphismProperty.Over.Hom.ext
    apply Scheme.hom_ext_of_forall
    intro x
    obtain ⟨W,m,hx,hw⟩ := localTranslate hs a b x
    let l := incl U W
    have eq := hw _ l (by rintro _ ⟨z,rfl⟩; exact z.2)
    have hm : m = 1 := by
      apply uniqueTranslate hr (l ≫ a ≫ d) (show (smaller U W).left from ⟨x,hx⟩)
      rw [hr.2.2.1.1,Category.comp_id,Category.assoc, Category.assoc, ← hd,
        ← Category.assoc a, ← Category.assoc l, eq, Category.assoc,e]
    rw [hm,hs.2.2.1.1,Category.comp_id] at eq
    exact ⟨W,hx,congrArg (fun z => z.left) eq⟩
  have hw : Y.smallEtaleTopology.W (yoneda.map d) := by
    rw [GrothendieckTopology.W_iff_isLocallyBijective]
    constructor
    · constructor
      intro U a b e
      have : a = b := inj e
      subst b
      apply coverAt
      intro x
      exact ⟨_,𝟙 _,rfl,x,rfl⟩
    · constructor
      intro U t
      change U ⟶ T at t
      apply coverAt
      intro x
      have : Etale V.hom := V.prop
      have : Etale U.hom := U.prop
      have : Surjective V.hom := hs.2.1
      let A := Scheme.Etale.mk (pullback.snd V.hom U.hom ≫ U.hom)
      let a : A ⟶ V := MorphismProperty.Over.homMk (pullback.fst _ _) pullback.condition
      let b : A ⟶ U := MorphismProperty.Over.homMk (pullback.snd _ _) rfl
      obtain ⟨z,hz⟩ := (pullback.snd V.hom U.hom).surjective x
      obtain ⟨W,m,hz',hm⟩ := localTranslate hr (a ≫ d) (b ≫ t) z
      let l := incl A W
      refine ⟨_,l ≫ b,⟨l ≫ a ≫ s m,?_⟩,⟨z,hz'⟩,hz⟩
      change (l ≫ a ≫ s m) ≫ d = (l ≫ b) ≫ t
      have eq := hm _ l (by rintro _ ⟨v,rfl⟩; exact v.2)
      rw [Category.assoc,Category.assoc,hd,← Category.assoc a,eq,Category.assoc]
  let F := yoneda.obj V
  let G := yoneda.obj T
  have hf : Presheaf.IsSheaf Y.smallEtaleTopology F := ((rep Y).obj V).property
  have hg : Presheaf.IsSheaf Y.smallEtaleTopology G := ((rep Y).obj T).property
  obtain ⟨a,ha⟩ := (hw F hf).surjective (𝟙 F)
  change yoneda.map d ≫ a = 𝟙 F at ha
  have : IsIso (yoneda.map d) := by
    refine ⟨a,ha,(hw G hg).injective ?_⟩
    change yoneda.map d ≫ a ≫ yoneda.map d = yoneda.map d ≫ 𝟙 G
    rw [← Category.assoc,ha,Category.id_comp,Category.comp_id]
  exact isIso_of_reflects_iso d yoneda

def asSection (p : X ⟶ Y) (a : X ⟶ T.left) (ha : a ≫ T.hom = p) :
    unitObj X ⟶ (change p).obj T :=
  MorphismProperty.Over.homMk (pullback.lift a (𝟙 _) (ha.trans (Category.id_comp _).symm))
    (pullback.lift_snd ..)

lemma uniqueTranslateOver (h : SchemeTorsor T r) (a : X ⟶ T.left)
    (x : X) {m n : M} (e : a ≫ (r m).left = a ≫ (r n).left) : m = n := by
  let p := a ≫ T.hom
  apply uniqueTranslate (pullScheme p (EtaImages.pushCover p) T r h)
    (asSection p a rfl) x
  apply MorphismProperty.Over.Hom.ext
  change (asSection p a rfl).left ≫ ((change p).map (r m)).left =
    (asSection p a rfl).left ≫ ((change p).map (r n)).left
  apply pullback.hom_ext
  · simp [asSection,change,e]
  · simp [asSection,change]

lemma translateOver (h : SchemeTorsor T r) (a b : X ⟶ T.left)
    (w : a ≫ T.hom = b ≫ T.hom) (x : X) :
    ∃ (W : X.Opens) (m : M), x ∈ W ∧ W.ι ≫ a ≫ (r m).left = W.ι ≫ b := by
  let p := b ≫ T.hom
  obtain ⟨W,m,hx,hw⟩ := localTranslate (pullScheme p (EtaImages.pushCover p) T r h)
    (asSection p a w) (asSection p b rfl) x
  let l := incl (unitObj X) W
  have eq := hw _ l (by rintro _ ⟨z,rfl⟩; exact z.2)
  have eq' := congrArg (fun g => g.left ≫ pullback.fst T.hom p) eq
  refine ⟨W,m,hx,?_⟩
  change (l.left ≫ (asSection p a w).left ≫ ((change p).map (r m)).left) ≫
    pullback.fst T.hom p = (l.left ≫ (asSection p b rfl).left) ≫ pullback.fst T.hom p at eq'
  simpa [asSection,change,l,incl] using eq'


section Patch
variable (f : Y ⟶ Z) (j : B ⟶ Z) (s : pullback f j ⟶ T.left) (r : M → (T ⟶ T))

def Meets (U : Z.Etale) : Prop := ∃ x : U.left, U.hom x ∈ Set.range j

lemma meetsOf {U V : Z.Etale} (l : V ⟶ U) : Meets j V → Meets j U := by
  rintro ⟨x,h⟩
  refine ⟨l.left x,?_⟩
  change (l.left ≫ U.hom) x ∈ Set.range j
  rwa [MorphismProperty.Over.w]

abbrev part (f : Y ⟶ Z) (U : Z.Etale) := (change f).obj U

abbrev proj (f : Y ⟶ Z) (U : Z.Etale) : (part f U).left ⟶ U.left :=
  pullback.fst U.hom f

lemma proj_nat {V U : Z.Etale} (l : V ⟶ U) :
    ((change f).map l).left ≫ proj f U = proj f V ≫ l.left := by
  simp [change,proj]

lemma proj_w (U : Z.Etale) : proj f U ≫ U.hom = (part f U).hom ≫ f :=
  pullback.condition

/-- Over a test object, choose a section on the first closed piece and
one constant label on the other piece when present. They must agree
after any further base change to the intersection. -/
structure Patch (U : Z.Etale) where
  a : part f U ⟶ T
  m : Meets j U → M
  agree : ∀ (h : Meets j U) {D : Scheme.{u}} (l : D ⟶ (part f U).left)
    (b : D ⟶ pullback f j), l ≫ (part f U).hom = b ≫ pullback.fst f j →
    l ≫ a.left = b ≫ s ≫ (r (m h)).left

variable {f j s r} {U V : Z.Etale}

omit [Group M] in
lemma Patch.ext {x y : Patch f j s r U} (ha : x.a = y.a) (hm : x.m = y.m) :
    x = y := by cases x; cases y; congr

def Patch.res (x : Patch f j s r U) (l : V ⟶ U) : Patch f j s r V where
  a := (change f).map l ≫ x.a
  m h := x.m (meetsOf j l h)
  agree h _ g b w := by
    have e := x.agree (meetsOf j l h) (g ≫ ((change f).map l).left) b (by
      rw [Category.assoc,MorphismProperty.Over.w]; exact w)
    rw [Category.assoc] at e
    exact e

def Patch.act (laws : RightLaws r) (x : Patch f j s r U) (n : M) : Patch f j s r U where
  a := x.a ≫ r n
  m h := x.m h * n
  agree h _ g b w := by
    rw [laws.2]
    change g ≫ x.a.left ≫ (r n).left = b ≫ s ≫ (r (x.m h)).left ≫ (r n).left
    rw [← Category.assoc,x.agree h g b w,Category.assoc,Category.assoc]

variable (f j s r) in
def patches : Pre Z where
  obj U := Patch f j s r U.unop
  map l := ↾fun x => x.res l.unop
  map_id U := by
    ext x
    apply Patch.ext
    · change (change f).map (𝟙 _) ≫ x.a = x.a
      rw [(change f).map_id,Category.id_comp]
    · rfl
  map_comp l k := by
    ext x
    apply Patch.ext
    · change (change f).map (k.unop ≫ l.unop) ≫ x.a = _
      rw [Functor.map_comp,Category.assoc]
      rfl
    · rfl

def translations (f : Y ⟶ Z) (j : B ⟶ Z) (s : pullback f j ⟶ T.left)
    (laws : RightLaws r) (n : M) : patches f j s r ⟶ patches f j s r where
  app _ := ↾fun x => x.act laws n
  naturality _ _ l := by
    ext x
    apply Patch.ext
    · exact Category.assoc _ _ _
    · rfl

lemma translationLaws (f : Y ⟶ Z) (j : B ⟶ Z) (s : pullback f j ⟶ T.left)
    (laws : RightLaws r) : RightLaws (translations f j s laws) := by
  constructor
  · ext U x
    apply Patch.ext
    · change x.a ≫ r 1 = x.a
      rw [laws.1,Category.comp_id]
    · exact funext fun h => mul_one (x.m h)
  · intro m n
    ext U x
    apply Patch.ext
    · change x.a ≫ r (m * n) = (x.a ≫ r m) ≫ r n
      rw [laws.2,Category.assoc]
    · exact funext fun h => (mul_assoc (x.m h) m n).symm

variable (f j s r) in
def restrictPatch : patches f j s r ⟶ (change f).op ⋙ yoneda.obj T where
  app _ := ↾fun x => x.a
  naturality _ _ _ := rfl

lemma liesOver (f : Y ⟶ Z) (U : Z.Etale) (x : U.left) :
    x ∈ Set.range (proj f U) ↔ U.hom x ∈ Set.range f := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,congrArg (fun l : (part f U).left ⟶ Z => l z) (proj_w f U).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    exact ⟨z,hz⟩

lemma patchFree (cov : Set.range f ∪ Set.range j = Set.univ) (hr : SchemeTorsor T r)
    (x : U.left) (a : Patch f j s r U) (m n : M)
    (e : a.act hr.2.2.1 m = a.act hr.2.2.1 n) : m = n := by
  have hx : U.hom x ∈ Set.range f ∪ Set.range j := cov.symm ▸ Set.mem_univ _
  rcases hx with hx|hx
  · obtain ⟨y,_⟩ := (liesOver f U x).mpr hx
    exact uniqueTranslate hr a.a y (congrArg Patch.a e)
  · exact mul_left_cancel (a := a.m ⟨x,hx⟩) (congrArg (fun b => b.m ⟨x,hx⟩) e)

lemma shrinkClosed (p : X ⟶ Z) [IsClosedImmersion p] (W : X.Opens) (x : Z)
    (hx : ∀ y, p y = x → y ∈ W) :
    ∃ V : Z.Opens, x ∈ V ∧ ∀ y, p y ∈ V → y ∈ W := by
  let S := p '' (W : Set X)ᶜ
  refine ⟨⟨Sᶜ,(p.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩,?_,?_⟩
  · rintro ⟨y,hy,e⟩
    exact hy (hx y e)
  · intro y h
    by_contra he
    exact h ⟨y,he,rfl⟩

lemma matchLabel (hr : SchemeTorsor T r) (a b : Patch f j s r U)
    (W : (part f U).left.Opens) (m : M)
    (hw : ∀ (V : Y.Etale) (l : V ⟶ part f U), Set.range l.left ⊆ W →
      l ≫ a.a ≫ r m = l ≫ b.a)
    (z : (part f U).left) (hz : z ∈ W) (hj : U.hom (proj f U z) ∈ Set.range j) :
    a.m ⟨_,hj⟩ * m = b.m ⟨_,hj⟩ := by
  let l := incl (part f U) W
  have e := hw _ l (by rintro _ ⟨x,rfl⟩; exact x.2)
  let p := l.left ≫ (part f U).hom
  let q := pullback.fst f j
  obtain ⟨v,hv⟩ := id hj
  have w : f ((part f U).hom z) = j v :=
    (congrArg (fun g : (part f U).left ⟶ Z => g z) (proj_w f U).symm).trans hv.symm
  obtain ⟨t,ht,_⟩ := Scheme.Pullback.exists_preimage_pullback _ _ w
  obtain ⟨x,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := q)
    ⟨z,hz⟩ t ht.symm
  let c := pullback.fst p q
  let d := pullback.snd p q
  have eq : (c ≫ l.left) ≫ (part f U).hom = d ≫ q := by
    rw [Category.assoc]; exact pullback.condition
  have meet : Meets j U := ⟨_,hj⟩
  apply uniqueTranslateOver hr (d ≫ s) x
  rw [hr.2.2.1.2]
  change (d ≫ s) ≫ (r (a.m meet)).left ≫ (r m).left = (d ≫ s) ≫ (r (b.m meet)).left
  rw [Category.assoc, Category.assoc, ← b.agree meet _ _ eq, ← Category.assoc s,
    ← Category.assoc, ← a.agree meet _ _ eq,Category.assoc,Category.assoc,Category.assoc]
  exact congrArg (fun k => c ≫ k.left) e

variable [IsClosedImmersion f] [IsClosedImmersion j]

lemma patchTrans (hr : SchemeTorsor T r) (a b : Patch f j s r U) (x : U.left) :
    ∃ (V : Z.Etale) (l : V ⟶ U), x ∈ Set.range l.left ∧
      ∃ m, (a.res l).act hr.2.2.1 m = b.res l := by
  classical
  have : IsClosedImmersion (proj f U) := inferInstanceAs (IsClosedImmersion (pullback.fst U.hom f))
  have step : ∃ (W : (part f U).left.Opens) (m : M),
      (∀ z, proj f U z = x → z ∈ W) ∧
      (∀ (V : Y.Etale) (l : V ⟶ part f U), Set.range l.left ⊆ W →
        l ≫ a.a ≫ r m = l ≫ b.a) ∧
      (∀ h : U.hom x ∈ Set.range j, a.m ⟨x,h⟩ * m = b.m ⟨x,h⟩) := by
    by_cases hx : x ∈ Set.range (proj f U)
    · obtain ⟨z,rfl⟩ := hx
      obtain ⟨W,m,hz,hw⟩ := localTranslate hr a.a b.a z
      refine ⟨W,m,fun y e => ?_,hw,matchLabel hr a b W m hw z hz⟩
      rwa [(proj f U).isClosedEmbedding.injective e]
    · let m := if h : Meets j U then (a.m h)⁻¹ * b.m h else 1
      refine ⟨⊥,m,fun z e => (hx ⟨z,e⟩).elim,?_,?_⟩
      · intro V l hl
        apply MorphismProperty.Over.Hom.ext
        apply Scheme.hom_ext_of_forall
        intro z
        exact (show False from hl ⟨z,rfl⟩).elim
      · intro h
        simp [m,show Meets j U from ⟨x,h⟩]
  obtain ⟨W,m,hx,hw,hm⟩ := step
  obtain ⟨O,ho,le⟩ := shrinkClosed (proj f U) W x hx
  obtain ⟨N,hn,avoid⟩ : ∃ N : U.left.Opens, x ∈ N ∧
      ∀ y ∈ N, U.hom y ∈ Set.range j → U.hom x ∈ Set.range j := by
    by_cases h : U.hom x ∈ Set.range j
    · exact ⟨⊤,trivial,fun _ _ _ => h⟩
    · exact ⟨U.hom ⁻¹ᵁ ⟨_,j.isClosedEmbedding.isClosed_range.isOpen_compl⟩,h,
        fun _ h' he => (h' he).elim⟩
  let l := incl U (O ⊓ N)
  refine ⟨_,l,⟨⟨x,ho,hn⟩,rfl⟩,m,Patch.ext ?_ ?_⟩
  · change ((change f).map l ≫ a.a) ≫ r m = (change f).map l ≫ b.a
    rw [Category.assoc]
    apply hw
    rintro _ ⟨z,rfl⟩
    apply le
    have e := congrArg (fun g : (part f (smaller U (O ⊓ N))).left ⟶ U.left => g z)
      (proj_nat f l)
    change (((change f).map l).left ≫ proj f U) z ∈ O
    rw [e]
    exact (proj f _ z).2.1
  · funext h
    obtain ⟨y,hy⟩ := h
    exact hm (avoid _ y.2.2 hy)

lemma patchNear (hr : SchemeTorsor T r) (hs : s ≫ T.hom = pullback.fst f j)
    (x : U.left) (a : part f U ⟶ T) :
    ∃ (V : Z.Etale) (l : V ⟶ U), x ∈ Set.range l.left ∧ Nonempty (Patch f j s r V) := by
  let p := (part f U).hom
  let q := pullback.fst f j
  let c := pullback.fst p q
  let d := pullback.snd p q
  let u := c ≫ proj f U
  have : IsClosedImmersion (proj f U) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst U.hom f))
  have : IsClosedImmersion u := by unfold u c q; infer_instance
  have w : (d ≫ s) ≫ T.hom = (c ≫ a.left) ≫ T.hom := by
    rw [Category.assoc,hs,Category.assoc,MorphismProperty.Over.w]
    exact pullback.condition.symm
  have step : ∃ (W : (pullback p q).Opens) (m : M),
      (∀ z, u z = x → z ∈ W) ∧ W.ι ≫ d ≫ s ≫ (r m).left = W.ι ≫ c ≫ a.left := by
    by_cases hx : x ∈ Set.range u
    · obtain ⟨z,rfl⟩ := hx
      obtain ⟨W,m,hz,hw⟩ := translateOver hr (d ≫ s) (c ≫ a.left) w z
      rw [Category.assoc d] at hw
      refine ⟨W,m,fun y e => ?_,hw⟩
      rwa [u.isClosedEmbedding.injective e]
    · refine ⟨⊥,1,fun z e => (hx ⟨z,e⟩).elim,?_⟩
      apply Scheme.hom_ext_of_forall
      intro z
      exact (show False from z.2).elim
  obtain ⟨W,m,hx,hw⟩ := step
  obtain ⟨O,ho,le⟩ := shrinkClosed u W x hx
  let l := incl U O
  let v := ((change f).map l).left
  refine ⟨_,l,⟨⟨x,ho⟩,rfl⟩,⟨⟨(change f).map l ≫ a, fun _ => m,?_⟩⟩⟩
  intro _ D g b e
  let t := pullback.lift (g ≫ v) b (show (g ≫ v) ≫ p = b ≫ q by
    rw [Category.assoc,MorphismProperty.Over.w]; exact e)
  have tc : t ≫ c = g ≫ v := pullback.lift_fst ..
  have td : t ≫ d = b := pullback.lift_snd ..
  have te : t ≫ u = g ≫ proj f (smaller U O) ≫ l.left := by
    unfold u
    rw [← Category.assoc,tc,Category.assoc,proj_nat]
  have ht : Set.range t ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    apply le
    change (t ≫ u) z ∈ O
    rw [te]
    exact (proj f _ (g z)).2
  have eq := congrArg (fun k => IsOpenImmersion.lift W.ι t ht ≫ k) hw
  rw [← Category.assoc,IsOpenImmersion.lift_fac,← Category.assoc (IsOpenImmersion.lift W.ι t ht),
    IsOpenImmersion.lift_fac,← Category.assoc t d,td,← Category.assoc t c,tc,
    Category.assoc] at eq
  exact eq.symm

lemma sectionNear (f : Y ⟶ Z) [IsClosedImmersion f] (hr : SchemeTorsor T r) (x : Z) :
    ∃ (U : Z.Etale) (z : U.left), U.hom z = x ∧ Nonempty (part f U ⟶ T) := by
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y,rfl⟩ := hx
    have : Etale T.hom := T.prop
    obtain ⟨t,rfl⟩ := hr.2.1.surj y
    obtain ⟨k,hk,_⟩ := EtaLiftEtale.basis f T.hom ⊤ t trivial
    let U := Scheme.Etale.mk k.p
    let a := k.square.lift (proj f U) (part f U).hom (proj_w f U)
    have e : a ≫ k.val.ι ≫ T.hom = (part f U).hom := k.square.lift_snd ..
    refine ⟨U,k.a ⟨t,hk⟩,?_,⟨MorphismProperty.Over.homMk (a ≫ k.val.ι) ?_⟩⟩
    · exact congrArg (fun p : k.val.toScheme ⟶ Z => p ⟨t,hk⟩) k.square.w
    · rw [Category.assoc,e]
  · let W : Z.Opens := ⟨_,f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    let U := Scheme.Etale.mk W.ι
    have : IsEmpty (part f U).left := by
      constructor
      intro z
      exact (proj f U z).2 ((liesOver f U _).mp ⟨z,rfl⟩)
    exact ⟨U,⟨x,hx⟩,rfl,⟨MorphismProperty.Over.homMk (isInitialOfIsEmpty.to T.left)
      (isInitialOfIsEmpty.hom_ext _ _)⟩⟩

lemma patchCover (hr : SchemeTorsor T r) (hs : s ≫ T.hom = pullback.fst f j)
    (x : Z) : ∃ (U : Z.Etale) (z : U.left), U.hom z = x ∧ Nonempty (Patch f j s r U) := by
  obtain ⟨U,z,rfl,⟨a⟩⟩ := sectionNear f hr x
  obtain ⟨V,l,⟨v,rfl⟩,h⟩ := patchNear hr hs z a
  exact ⟨V,v,congrArg (fun p : V.left ⟶ Z => p v) (MorphismProperty.Over.w l).symm,h⟩

end Patch

lemma sheetsExist (Z : Scheme.{u}) (M : Type u) [Finite M] : Nonempty (Sheets Z M) := by
  obtain ⟨G,p,_,he,i,hi,c,d⟩ := EtaLocSys.sheets Z M
  refine ⟨⟨unitObj Z,MorphismProperty.Over.mkIdTerminal @Etale Z,Scheme.Etale.mk p,
    fun m => MorphismProperty.Over.homMk (i m) (hi m),?_,d⟩⟩
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (c x)

/-- Gluing along a closed cover by sheafifying the matching sections.
The second piece carries the trivial torsor. -/
lemma closedCover [Finite M] (f : Y ⟶ Z) [IsClosedImmersion f]
    (j : B ⟶ Z) [IsClosedImmersion j] (cov : Set.range f ∪ Set.range j = Set.univ)
    (hr : SchemeTorsor T r) (s : pullback f j ⟶ T.left) (hs : s ≫ T.hom = pullback.fst f j) :
    ∃ (U : Z.Etale) (t : M → (U ⟶ U)), SchemeTorsor U t ∧
      ∃ e : (change f).obj U ≅ T, ∀ m, (change f).map (t m) ≫ e.hom = e.hom ≫ r m := by
  have : Y.smallEtaleTopology.Subcanonical := EtaLocSys.subcanonical Y
  have : Z.smallEtaleTopology.Subcanonical := EtaLocSys.subcanonical Z
  obtain ⟨D⟩ := sheetsExist Z M
  let v := translations f j s hr.2.2.1
  have hw : Z.smallEtaleTopology.W (shear v) := shearW v
    (fun _ x a m n e => patchFree cov hr x a m n e)
    (fun _ a b x => patchTrans hr a b x)
  obtain ⟨U,t,ht,d,hd⟩ := realize f (EtaImages.continuity.1 f) EtaTorsor.classification
    D T r v (translationLaws f j s hr.2.2.1) (patchCover hr hs) hw
    (restrictPatch f j s r) (fun _ => rfl)
  have := equivariantIso (pullScheme f (EtaImages.pushCover f) U t ht) hr d hd
  exact ⟨U,t,ht,asIso d,hd⟩

theorem extend : Specs.GeoVolumeTwo.EtaPatch.extend.{u} := by
  intro k _ _ Y Z p _ f _ M _ _ T r hr
  obtain ⟨B,j,_,hj,cov,s,hs⟩ := finiteLinePieces k p f T r hr
  exact closedCover f j cov hr s hs

end GeoVolumeTwo.EtaPatch
