import Mathlib.RingTheory.Spectrum.Prime.RingHom
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLiftEtale
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatThick

open AlgebraicGeometry CategoryTheory Limits
open GeoVolumeTwo.EtaTorsor GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatThick
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Thickening
variable {X B : Scheme.{u}} (i : X ⟶ B) [IsClosedImmersion i] [Surjective i]

omit [IsClosedImmersion i] [Surjective i] in
lemma changeEquiv
    (maps : ∀ (Y Z : Over B) [Etale Y.hom] [Etale Z.hom],
      Function.Bijective (fun f : Y ⟶ Z => (baseChange i).map f))
    (objects : ∀ (Y : Over X) [Etale Y.hom], ∃ Z : Over B, Etale Z.hom ∧
      Nonempty ((baseChange i).obj Z ≅ Y) ∧ (IsFinite Y.hom → IsFinite Z.hom)) :
    (change i).IsEquivalence := by
  constructor
  · constructor
    intro A D f g h
    have := (@maps (Over.mk A.hom) (Over.mk D.hom) A.prop D.prop).1
      (a₁ := Over.homMk f.left (MorphismProperty.Over.w f))
      (a₂ := Over.homMk g.left (MorphismProperty.Over.w g))
      (Over.OverMorphism.ext (congrArg (fun z => z.left) h))
    exact MorphismProperty.Over.Hom.ext (congrArg (fun z => z.left) this)
  · constructor
    intro A D f
    obtain ⟨g,hg⟩ := (@maps (Over.mk A.hom) (Over.mk D.hom) A.prop D.prop).2
      (Over.homMk f.left (MorphismProperty.Over.w f))
    exact ⟨MorphismProperty.Over.homMk g.left (Over.w g),
      MorphismProperty.Over.Hom.ext (congrArg (fun z => z.left) hg)⟩
  · constructor
    intro Y
    obtain ⟨Z,hZ,⟨e⟩,-⟩ := @objects (Over.mk Y.hom) Y.prop
    exact ⟨MorphismProperty.Over.mk ⊤ Z.hom hZ,
      ⟨MorphismProperty.Over.isoMk ((Over.forget X).mapIso e) (Over.w e.hom)⟩⟩

variable (F : X.Etale ⥤ B.Etale) (ε : F ⋙ change i ≅ 𝟭 X.Etale)

def pointMap (Y : X.Etale) : Y.left ⟶ (F.obj Y).left :=
  (ε.inv.app Y).left ≫ pullback.fst (F.obj Y).hom i

lemma pointMap_bij (Y : X.Etale) : Function.Bijective (pointMap i F ε Y) := by
  have : IsIso (ε.inv.app Y).left := by infer_instance
  change Function.Bijective ((pullback.fst (F.obj Y).hom i) ∘ (ε.inv.app Y).left)
  exact Function.Bijective.comp
    ⟨(pullback.fst (F.obj Y).hom i).isClosedEmbedding.injective,
     (pullback.fst (F.obj Y).hom i).surjective⟩
    ⟨(ε.inv.app Y).left.isClosedEmbedding.injective,(ε.inv.app Y).left.surjective⟩

omit [IsClosedImmersion i] [Surjective i] in
lemma pointMap_nat {Y Z : X.Etale} (f : Y ⟶ Z) :
    pointMap i F ε Y ≫ (F.map f).left = f.left ≫ pointMap i F ε Z := by
  have h := congrArg (fun g => g.left) (ε.inv.naturality f)
  change f.left ≫ (ε.inv.app Z).left = (ε.inv.app Y).left ≫
    ((change i).map (F.map f)).left at h
  unfold pointMap
  rw [← Category.assoc f.left, h, Category.assoc, Category.assoc]
  simp [change]

variable [F.IsEquivalence] {M : Type u} [Group M]

def liftSheets (D : Sheets X M) : Sheets B M where
  T := F.obj D.T
  t := IsTerminal.isTerminalObj F _ D.t
  G := F.obj D.G
  i m := F.map (D.i m)
  cover := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := (pointMap_bij i F ε D.G).2 y
    have hx : x ∈ ⋃ m, Set.range (D.i m).left := by rw [D.cover]; trivial
    obtain ⟨m,z,rfl⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨m,pointMap i F ε D.T z,
      congr($(pointMap_nat i F ε (D.i m)) z)⟩
  disjoint := by
    intro m n x y h
    obtain ⟨x,rfl⟩ := (pointMap_bij i F ε D.T).2 x
    obtain ⟨y,rfl⟩ := (pointMap_bij i F ε D.T).2 y
    apply D.disjoint m n x y
    apply (pointMap_bij i F ε D.G).1
    exact (congr($(pointMap_nat i F ε (D.i m)) x)).symm.trans
      (h.trans congr($(pointMap_nat i F ε (D.i n)) y))

include ε in
lemma transport (Y : X.Etale) (a : M → (Y ⟶ Y)) (h : SchemeTorsor Y a)
    (fin : IsFinite (F.obj Y).hom) : SchemeTorsor (F.obj Y) (F.map ∘ a) := by
  obtain ⟨_,hs,⟨h1,hm⟩,D,E,hE,hL⟩ := h
  let A := PreservesLimitPair.iso F Y D.G
  let B' := PreservesLimitPair.iso F Y Y
  let D' := liftSheets i F ε D
  refine ⟨fin,?_,⟨?_,?_⟩,D',A.symm ≪≫ F.mapIso E ≪≫ B',?_,?_⟩
  · constructor
    intro b
    obtain ⟨x,rfl⟩ := i.surjective b
    obtain ⟨y,rfl⟩ := Y.hom.surjective x
    refine ⟨pointMap i F ε Y y,?_⟩
    have hw : pointMap i F ε Y ≫ (F.obj Y).hom = Y.hom ≫ i := by
      unfold pointMap
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ i) (MorphismProperty.Over.w (ε.inv.app Y))
    exact congr($(hw) y)
  · simp [h1]
  · intro m n
    simp [hm]
  · apply (cancel_epi A.hom).mp
    change A.hom ≫ (A.inv ≫ F.map E.hom ≫ B'.hom) ≫ prod.fst = A.hom ≫ prod.fst
    rw [Category.assoc A.inv,A.hom_inv_id_assoc]
    simp [A,B',← F.map_comp,hE]
  · intro m
    let u := prod.lift (𝟙 Y) (D.label Y m)
    have label : D'.label (F.obj Y) m = F.map (D.label Y m) := by
      unfold Sheets.label
      rw [F.map_comp]
      exact congrArg (· ≫ F.map (D.i m)) (D'.t.hom_ext _ _)
    have hu : F.map u ≫ A.hom = prod.lift (𝟙 (F.obj Y)) (D'.label (F.obj Y) m) := by
      rw [label]
      change F.map u ≫ A.hom = prod.lift (𝟙 (F.obj Y)) (F.map (D.label Y m))
      apply prod.hom_ext <;> simp [A,u,← F.map_comp]
    change prod.lift (𝟙 (F.obj Y)) (D'.label (F.obj Y) m) ≫
      (A.inv ≫ F.map E.hom ≫ B'.hom) ≫ prod.snd = F.map (a m)
    rw [← hu,Category.assoc,Category.assoc A.inv,A.hom_inv_id_assoc]
    rw [Category.assoc,show B'.hom ≫ prod.snd = F.map prod.snd by simp [B'],
      ← F.map_comp,← F.map_comp]
    exact congrArg F.map (hL m)

lemma thickLift [hEq : (change i).IsEquivalence]
    (finite : ∀ (Z : Over B) [Etale Z.hom],
      IsFinite ((baseChange i).obj Z).hom → IsFinite Z.hom)
    (Y : X.Etale) (a : M → (Y ⟶ Y)) (h : SchemeTorsor Y a) : ∃ (T : B.Etale) (b : M → (T ⟶ T)), SchemeTorsor T b ∧
      ∃ e : (change i).obj T ≅ Y,
        ∀ m, (change i).map (b m) ≫ e.hom = e.hom ≫ a m := by
  let G := (change i).inv
  let e : G ⋙ change i ≅ 𝟭 X.Etale := (change i).asEquivalence.counitIso
  have hf : IsFinite (G.obj Y).hom := by
    apply @finite (Over.mk (G.obj Y).hom) (G.obj Y).prop
    change IsFinite ((G ⋙ change i).obj Y).hom
    rw [← MorphismProperty.Over.w (e.hom.app Y)]
    have := h.1
    change IsFinite ((e.hom.app Y).left ≫ Y.hom)
    infer_instance
  refine ⟨_,_,transport i G e Y a h hf, e.app Y, ?_⟩
  intro m
  exact e.hom.naturality (a m)

/-- Equivariant extension across a surjective closed immersion. -/
theorem liftAcross (Y : X.Etale) (a : M → (Y ⟶ Y)) (h : SchemeTorsor Y a) :
    ∃ (T : B.Etale) (b : M → (T ⟶ T)), SchemeTorsor T b ∧
      ∃ e : (change i).obj T ≅ Y,
        ∀ m, (change i).map (b m) ≫ e.hom = e.hom ≫ a m := by
  have : (change i).IsEquivalence :=
    changeEquiv i (EtaLiftEtale.maps i) (EtaLiftEtale.objects i)
  exact thickLift i (fun Z _ => (EtaLiftEtale.baseChange_properties i Z).2.mp) Y a h

end Thickening

/-- Application over the projective-line cover after a nilpotent quotient
of the parameter ring, leaving the pullback square explicit. -/
theorem liftQuotient {A B : CommRingCat.{u}} (q : A ⟶ B)
    (hq : Function.Surjective q.hom) (hn : IsNilpotent (RingHom.ker q.hom))
    {W : Scheme.{u}} (p : W ⟶ Spec A) {M : Type u} [Group M]
    (Y : (pullback p (Spec.map q)).Etale) (a : M → (Y ⟶ Y)) (h : SchemeTorsor Y a) :
    ∃ (T : W.Etale) (b : M → (T ⟶ T)), SchemeTorsor T b ∧
      ∃ e : (change (pullback.fst p (Spec.map q))).obj T ≅ Y,
        ∀ m, (change (pullback.fst p (Spec.map q))).map (b m) ≫ e.hom = e.hom ≫ a m := by
  have : IsClosedImmersion (Spec.map q) := IsClosedImmersion.spec_of_surjective q hq
  have : Surjective (Spec.map q) := by
    constructor
    change Function.Surjective (PrimeSpectrum.comap q.hom)
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hq]
    apply Set.eq_univ_of_forall
    intro x r hr
    obtain ⟨n,hn⟩ := hn
    apply x.isPrime.mem_of_pow_mem (n := n)
    have ht := Ideal.pow_mem_pow (I := RingHom.ker q.hom) hr n
    rw [hn] at ht
    exact (show r^n = 0 from ht) ▸ x.asIdeal.zero_mem
  exact liftAcross _ Y a h

/-- The comparison between two reductions lifts uniquely, including equivariance. -/
theorem uniqueLiftIso : Specs.GeoVolumeTwo.EtaFlatThick.uniqueLiftIso.{u} := by
  intro X B i _ _ M _ T U b c e he
  have : (change i).IsEquivalence :=
    changeEquiv i (EtaLiftEtale.maps i) (EtaLiftEtale.objects i)
  let f := (change i).preimageIso e
  have hf : (change i).map f.hom = e.hom := (change i).map_preimage _
  refine ⟨f.hom, ⟨inferInstance, hf, ?_⟩, ?_⟩
  · intro m
    apply (change i).map_injective
    rw [Functor.map_comp, Functor.map_comp, hf, he]
  · intro g hg
    exact (change i).map_injective (hg.2.1.trans hf.symm)

end GeoVolumeTwo.EtaFlatThick
