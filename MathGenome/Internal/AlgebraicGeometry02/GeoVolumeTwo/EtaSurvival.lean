import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Connected
import Mathlib.Algebra.Homology.ShortComplex.Ab
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSurvivalPieces
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaRelativePull
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaRelativeColimit
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaObstruction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaStalk
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSurvival
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Stalk

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
universe u
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace GeoVolumeTwo.EtaSurvival
open Scheme.IdealSheafData
variable {T : Scheme.{u}}

def Factors {Y X : Scheme.{u}} (a : Y ⟶ T) (b : X ⟶ T) := ∃ l : Y ⟶ X, l ≫ b = a

/-- For monomorphisms the limit is characterized by simultaneous factorization. -/
structure Laws (P : ∀ {X : Scheme.{u}}, (X ⟶ T) → Prop) : Prop where
  start : P (𝟙 T)
  inhabited : ∀ {X : Scheme.{u}} (a : X ⟶ T), P a → Nonempty X
  split : ∀ {X O Z : Scheme.{u}} (a : X ⟶ T) [QuasiCompact a] [QuasiSeparated a],
    P a → ∀ (j : O ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
      (i : Z ⟶ X) [IsClosedImmersion i], Set.range i = (Set.range j)ᶜ →
      P (j ≫ a) ∨ P (i ≫ a)
  inter : ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ T) [∀ i, Mono (f i)]
    [∀ i, QuasiCompact (f i)] [∀ i, QuasiSeparated (f i)],
    (∀ i j, i ≤ j → ∃ r : X i ⟶ X j, IsAffineHom r ∧ r ≫ f j = f i) →
    (∀ i, P (f i)) → ∀ {L : Scheme.{u}} (l : L ⟶ T) [Mono l],
    (∀ {Y : Scheme.{u}} (a : Y ⟶ T), Factors a l ↔ ∀ i, Factors a (f i)) → P l

variable {P : ∀ {X : Scheme.{u}}, (X ⟶ T) → Prop} (h : Laws P)
include h

lemma isoChange {X Y : Scheme.{u}} (a : X ⟶ T) [Mono a] [QuasiCompact a]
    [QuasiSeparated a] (ha : P a) (e : Y ⟶ X) [IsIso e] : P (e ≫ a) := by
  refine h.inter (I := PUnit.{u+1}) (X := fun _ => X) (fun _ => a)
    (fun _ _ _ => ⟨𝟙 _, inferInstance, Category.id_comp _⟩) (fun _ => ha) _ ?_
  intro Z b
  constructor
  · rintro ⟨m, rfl⟩ _
    exact ⟨m ≫ e, Category.assoc _ _ _⟩
  · intro H
    obtain ⟨m, rfl⟩ := H PUnit.unit
    exact ⟨m ≫ inv e, by simp⟩

lemma minimalClosed : ∃ I : T.IdealSheafData, Maximal (fun J => P J.subschemeι) I := by
  have hb : P (⊥ : T.IdealSheafData).subschemeι := by
    simpa using isoChange h (𝟙 T) h.start (⊥ : T.IdealSheafData).subschemeι
  let S := {I : T.IdealSheafData | P I.subschemeι}
  suffices aux : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub by
    obtain ⟨m, _, hm⟩ := zorn_le_nonempty₀ S aux ⊥ hb
    exact ⟨m, hm⟩
  intro c hc chain y hy
  let J := ⨆ i : c, i.val
  refine ⟨J, ?_, fun i hi => le_iSup (fun i : c => i.val) ⟨i, hi⟩⟩
  let : Nonempty c := ⟨⟨y, hy⟩⟩
  let : IsDirected c (· ≤ ·) := ⟨fun i j => by
    rcases chain.total i.property j.property with hij | hji
    · exact ⟨j, hij, le_rfl⟩
    · exact ⟨i, le_rfl, hji⟩⟩
  refine h.inter (I := cᵒᵈ) (X := fun i => (OrderDual.ofDual i).val.subscheme)
    (fun i => (OrderDual.ofDual i).val.subschemeι) ?_ (fun i => hc (OrderDual.ofDual i).property)
    J.subschemeι ?_
  · intro i j hij
    let a := (OrderDual.ofDual i).val
    let b := (OrderDual.ofDual j).val
    have w : b ≤ a := hij
    have : IsClosedImmersion (inclusion w ≫ b.subschemeι) := by
      rw [inclusion_subschemeι]; infer_instance
    have := IsClosedImmersion.of_comp_isClosedImmersion (inclusion w) b.subschemeι
    exact ⟨inclusion w, inferInstance, inclusion_subschemeι w⟩
  · intro Y a
    constructor
    · rintro ⟨r, rfl⟩ i
      have w : (OrderDual.ofDual i).val ≤ J := le_iSup (fun i : c => i.val) _
      exact ⟨r ≫ inclusion w, by simp⟩
    · intro H
      have w : J.subschemeι.ker ≤ a.ker := by
        rw [ker_subschemeι]
        apply iSup_le
        intro i
        obtain ⟨r, hr⟩ := H (OrderDual.toDual i)
        rw [← hr]
        simpa using r.le_ker_comp i.val.subschemeι
      exact ⟨_, IsClosedImmersion.lift_fac _ _ w⟩

lemma opensSurvive {I : T.IdealSheafData} (hm : Maximal (fun J => P J.subschemeι) I)
    (U : I.subscheme.Opens) [QuasiCompact U.ι] (x : I.subscheme) (hx : x ∈ U) :
    P (U.ι ≫ I.subschemeι) := by
  let D := vanishingIdeal (X := I.subscheme) ⟨(U : Set I.subscheme)ᶜ, U.isOpen.isClosed_compl⟩
  have hc : Set.range D.subschemeι = (Set.range U.ι)ᶜ := by
    rw [range_subschemeι, Scheme.Opens.range_ι]
    exact coe_support_vanishingIdeal _
  refine (h.split _ hm.1 U.ι D.subschemeι hc).resolve_right ?_
  intro H
  let a := D.subschemeι ≫ I.subschemeι
  have ha : P a.ker.subschemeι := by
    have q := isoChange h a H (inv a.toImage)
    have e : inv a.toImage ≫ a = a.imageι := (IsIso.inv_comp_eq _).mpr a.toImage_imageι.symm
    rwa [e] at q
  have eq : I.subschemeι.ker = a.ker := by
    have le := D.subschemeι.le_ker_comp I.subschemeι
    rw [ker_subschemeι] at le ⊢
    exact le.antisymm (hm.2 ha le)
  have := IsClosedImmersion.isIso_of_ker_eq a I.subschemeι D.subschemeι rfl eq.symm
  have hmem : x ∈ Set.range D.subschemeι := ⟨inv D.subschemeι x, by simp [← Scheme.Hom.comp_apply]⟩
  rw [hc, Scheme.Opens.range_ι] at hmem
  exact hmem hx

omit h in
lemma factorsStalk {X Y : Scheme.{u}} (x : X) (a : Y ⟶ X)
    (ha : ∀ U : X.Opens, IsAffineOpen U → x ∈ U → Factors a U.ι) :
    Factors a (X.fromSpecStalk x) := by
  have sub (U : X.Opens) (hx : x ∈ U) : ⊤ ≤ a ⁻¹ᵁ U := by
    obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    obtain ⟨r, rfl⟩ := ha V hV hxV
    exact fun y _ => hVU (r y).property
  let D := (OpenNhds.inclusion x).op ⋙ X.presheaf
  let C : Cocone D := { pt := Γ(Y, ⊤)
                        ι := { app := fun i => a.appLE i.unop.1 ⊤ (sub _ i.unop.2)
                               naturality := by
                                 intro i j f
                                 exact (a.map_appLE (sub _ j.unop.2)
                                   ((OpenNhds.inclusion x).op.map f)).trans
                                   (Category.comp_id _).symm } }
  let φ : X.presheaf.stalk x ⟶ Γ(Y, ⊤) := colimit.desc D C
  refine ⟨Y.toSpecΓ ≫ Spec.map φ, ?_⟩
  obtain ⟨U,hU,hxU,_⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  have eq : X.presheaf.germ U x hxU ≫ φ = a.appLE U ⊤ (sub U hxU) :=
    colimit.ι_desc C (op ⟨U,hxU⟩)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU, IsAffineOpen.fromSpecStalk,
    Category.assoc, ← Spec.map_comp_assoc, eq]
  have : IsIso (⊤ : Y.Opens).ι := inferInstanceAs (IsIso Y.topIso.hom)
  apply (cancel_epi (⊤ : Y.Opens).ι).mp
  rw [← Category.assoc, ← Scheme.Opens.toSpecΓ_top, Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc,
    IsAffineOpen.toSpecΓ_fromSpec]
  simp

lemma stalkSurvives [QuasiSeparatedSpace T] {I : T.IdealSheafData}
    (hm : Maximal (fun J => P J.subschemeι) I) (x : I.subscheme) :
    P (I.subscheme.fromSpecStalk x ≫ I.subschemeι) := by
  let X := I.subscheme
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated I.subschemeι
  let N := {U : X.Opens // IsAffineOpen U ∧ x ∈ U}
  have base (U : X.Opens) (hx : x ∈ U) : ∃ V : N, V.val ≤ U := by
    obtain ⟨V,hV,hxV,hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    exact ⟨⟨V,hV,hxV⟩,hVU⟩
  have : Nonempty N := ⟨(base ⊤ trivial).choose⟩
  have : IsDirected N (· ≥ ·) := ⟨fun U V => by
    obtain ⟨W,hW⟩ := base (U.val ⊓ V.val) ⟨U.property.2,V.property.2⟩
    exact ⟨W,hW.trans inf_le_left,hW.trans inf_le_right⟩⟩
  have aff (i : N) : IsAffine i.val.toScheme := i.property.1
  refine h.inter (I := N) (X := fun i => i.val.toScheme)
    (fun i => i.val.ι ≫ I.subschemeι) ?_
    (fun i => opensSurvive h hm i.val x i.property.2) _ ?_
  · intro i j hij
    exact ⟨X.homOfLE hij, inferInstance, by simp⟩
  · intro Y a
    constructor
    · rintro ⟨r,rfl⟩ i
      exact ⟨r ≫ i.val.fromSpecStalkOfMem x i.property.2, by simp [X]⟩
    · intro H
      obtain ⟨i⟩ := ‹Nonempty N›
      obtain ⟨r,hr⟩ := H i
      obtain ⟨m,hm'⟩ := factorsStalk x (r ≫ i.val.ι) (by
        intro U hU hx
        obtain ⟨s,hs⟩ := H ⟨U,hU,hx⟩
        exact ⟨s, (cancel_mono I.subschemeι).mp (by rw [Category.assoc, Category.assoc, hs, hr])⟩)
      exact ⟨m, by rw [← Category.assoc, hm', Category.assoc, hr]⟩

lemma reduction {X Z : Scheme.{u}} (a : X ⟶ T) [QuasiCompact a] [QuasiSeparated a]
    (ha : P a) (i : Z ⟶ X) [IsClosedImmersion i] (hi : Set.range i = Set.univ) :
    P (i ≫ a) := by
  have : CompactSpace (⊥ : X.Opens).toScheme := by
    change CompactSpace (↥(⊥ : X.Opens))
    exact isCompact_iff_compactSpace.mp isCompact_empty
  have : QuasiCompact (⊥ : X.Opens).ι := by
    rw [quasiCompact_iff_forall_isAffineOpen]
    intro U _
    convert isCompact_empty
    ext y
    exact (show False from y.property).elim
  refine (h.split _ ha (⊥ : X.Opens).ι i (by rw [hi, Scheme.Opens.range_ι]; simp)).resolve_left ?_
  intro hp
  obtain ⟨y⟩ := h.inhabited _ hp
  exact y.property

/-- Localize first, then remove nilpotents. At a minimal point the entire
spectrum of the local ring is supported at its closed point. -/
lemma fieldOfLaws [QuasiSeparatedSpace T] :
    ∃ (E : Type u) (_ : Field E) (a : Spec (.of E) ⟶ T), P a := by
  obtain ⟨I,hm⟩ := minimalClosed h
  obtain ⟨z⟩ := h.inhabited _ hm.1
  have hc := irreducibleComponent_mem_irreducibleComponents z
  let x := hc.1.genericPoint
  have hx : closure {x} ∈ irreducibleComponents I.subscheme := by
    rw [hc.1.closure_genericPoint isClosed_irreducibleComponent]
    exact hc
  let L := Spec (I.subscheme.presheaf.stalk x)
  let f := I.subscheme.fromSpecStalk x
  have same (y : L) : f y = x := by
    have hy : f y ⤳ x := by
      change f y ∈ {t | t ⤳ x}
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨y,rfl⟩
    exact (hy.antisymm (specializes_iff_closure_subset.mpr
      (hx.2 isIrreducible_singleton.closure hy.closure_subset))).eq
  let y : L := IsLocalRing.closedPoint (I.subscheme.presheaf.stalk x)
  have full : ({y} : Set L) = Set.univ := Set.eq_univ_of_forall fun w =>
    f.isEmbedding.injective ((same w).trans (same y).symm)
  have : IsClosedImmersion (L.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp (by rw [full]; exact isClosed_univ)
  exact ⟨L.residueField y, inferInstance, _, reduction h (f ≫ I.subschemeι)
    (stalkSurvives h hm x) (L.fromSpecResidueField y)
    ((Scheme.range_fromSpecResidueField _).trans full)⟩

open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
open GeoVolumeTwo.Etale.Obstruction GeoVolumeTwo.Etale.Pieces
attribute [local instance] HasDerivedCategory.standard
omit h
lemma stalkWitness {X : Scheme.{u}} {A B : AbSheaf X} (f : A ⟶ B) [Mono f]
    (hf : ¬ IsIso f) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (v : Point X Ω)
      (x : (stalkAb v).obj B), (stalkAb v).map (cokernel.π f) x ≠ 0 := by
  by_contra! H
  have hz : IsIso (0 : cokernel f ⟶ cokernel f) := by
    apply (EtaStalk.isoAb X _).mpr
    intro Ω _ _ v
    have e : (stalkAb v).map (cokernel.π f) = 0 := by
      ext x
      exact H Ω inferInstance inferInstance v x
    have z := IsZero.of_epi_eq_zero _ e
    rw [z.eq_of_tgt ((stalkAb v).map 0) (𝟙 _)]
    infer_instance
  have z := IsZero.of_epi_eq_zero _ (rfl : (0 : cokernel f ⟶ cokernel f) = 0)
  have := Abelian.epi_of_cokernel_π_eq_zero f (z.eq_of_tgt _ _)
  exact hf (isIso_of_mono_of_epi f)

lemma emptyZero {X : Scheme.{u}} [IsEmpty X] (F : AbSheaf X) : IsZero F := by
  have : IsIso (0 : F ⟶ F) := by
    apply (EtaStalk.isoAb X _).mpr
    intro Ω _ _ v
    exact isEmptyElim (v default)
  exact IsZero.of_epi_eq_zero _ (rfl : (0 : F ⟶ F) = 0)

variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {V S U : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)
  (q : ℕ) (F : AbSheaf T) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (v : Point (pullback p b) Ω)
  (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F))

lemma nonemptyPiece {O : Scheme.{u}} (j : O ⟶ T) (hj : survives s p b g j q F v x) :
    Nonempty O := by
  by_contra! hempty
  let M := (inverseImage AddCommGrpCat.{u} j).obj F
  have hz := emptyZero M
  have h1 := (singleFunctor _ 0).map_isZero hz
  have h2 := (s.pull (l p b g j)).map_isZero h1
  have h3 := (push AddCommGrpCat.{u} c (d p b g j ≫ k p b g)).map_isZero h2
  have h4 := (homologyFunctor _ (q : ℤ)).map_isZero h3
  have he := h4.eq_of_src (cokernel.π (onPiece s p b g j q M)) 0
  apply hj
  change (stalkAb v).map (_ ≫ cokernel.π (onPiece s p b g j q M)) x = 0
  rw [he, comp_zero, Functor.map_zero]
  rfl

section Intersection
variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
  {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ T) [∀ i, Mono (f i)]
  (tr : ∀ i j, i ≤ j → ∃ r : X i ⟶ X j, IsAffineHom r ∧ r ≫ f j = f i)

def stages : I ⥤ Scheme.{u} where
  obj := X
  map {i j} a := (tr i j a.le).choose
  map_id i := (cancel_mono (f i)).mp ((tr i i le_rfl).choose_spec.2.trans (Category.id_comp _).symm)
  map_comp {i j k} a b := by
    apply (cancel_mono (f k)).mp
    rw [Category.assoc, (tr j k b.le).choose_spec.2, (tr i j a.le).choose_spec.2]
    exact (tr i k (a.le.trans b.le)).choose_spec.2

omit [Nonempty I] [IsDirected I (· ≥ ·)] in
lemma stagesAffine {i j : I} (a : i ⟶ j) : IsAffineHom ((stages f tr).map a) :=
  (tr i j a.le).choose_spec.1

variable {L : Scheme.{u}} (m : L ⟶ T) [Mono m]
  (hp : ∀ {Y : Scheme.{u}} (a : Y ⟶ T), Factors a m ↔ ∀ i, Factors a (f i))

def interCone : Cone (stages f tr) where
  pt := L
  π := { app := fun i => ((hp m).mp ⟨𝟙 _, Category.id_comp _⟩ i).choose
         naturality := by
           intro i j a
           apply (cancel_mono (f j)).mp
           simp only [Functor.const_obj_map, Category.assoc, stages,
             (tr i j a.le).choose_spec.2, ((hp m).mp ⟨𝟙 _, Category.id_comp _⟩ i).choose_spec,
             ((hp m).mp ⟨𝟙 _, Category.id_comp _⟩ j).choose_spec]
           exact Category.id_comp _ }

omit [Nonempty I] [IsDirected I (· ≥ ·)] [Mono m] in
lemma interCone_leg (i : I) : (interCone f tr m hp).π.app i ≫ f i = m :=
  ((hp m).mp ⟨𝟙 _, Category.id_comp _⟩ i).choose_spec

def interIsLimit : IsLimit (interCone f tr m hp) := by
  let i₀ : I := Classical.arbitrary I
  have eq (c : Cone (stages f tr)) (i j : I) (hij : i ≤ j) :
      c.π.app j ≫ f j = c.π.app i ≫ f i := by
    rw [← c.w (homOfLE hij), Category.assoc]
    exact congrArg (c.π.app i ≫ ·) (tr i j hij).choose_spec.2
  have w (c : Cone (stages f tr)) (i : I) : c.π.app i ≫ f i = c.π.app i₀ ≫ f i₀ := by
    obtain ⟨j,hj,hj'⟩ := exists_le_le i i₀
    exact (eq c j i hj).trans (eq c j i₀ hj').symm
  have fac (c : Cone (stages f tr)) : Factors (c.π.app i₀ ≫ f i₀) m :=
    (hp _).mpr fun i => ⟨_, w c i⟩
  refine { lift := fun c => (fac c).choose, fac := ?_, uniq := ?_ }
  · intro c i
    apply (cancel_mono (f i)).mp
    rw [Category.assoc, interCone_leg, (fac c).choose_spec, w c i]
  · intro c r hr
    apply (cancel_mono m).mp
    rw [(fac c).choose_spec, ← interCone_leg f tr m hp i₀, ← Category.assoc, hr]
end Intersection

set_option backward.defeqAttrib.useBackward true
lemma detectAffine {A B : AbSheaf (pullback p b)} (f : A ⟶ B)
    (H : ∀ (R : CommRingCat.{u}) (j : Spec R ⟶ U) [IsOpenImmersion j],
      IsIso ((inverseImage AddCommGrpCat.{u} ((align p b j).inv ≫ k p b j)).map f)) : IsIso f := by
  apply (EtaStalk.isoAb _ _).mpr
  intro K _ _ t
  let a := t ≫ vertical p b
  obtain ⟨R,j,hj,hr,_⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (show a default ∈ (⊤ : U.Opens) from trivial)
  have hh : Set.range a ⊆ Set.range j := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y default]
    exact hr
  let z₀ : Point (pullback j (vertical p b)) K := pullback.lift (IsOpenImmersion.lift j a hh) t
    (IsOpenImmersion.lift_fac j a hh)
  have e₀ : z₀ ≫ k p b j = t := pullback.lift_snd _ _ _
  let z := z₀ ≫ (align p b j).hom
  have e : z ≫ (align p b j).inv ≫ k p b j = t := by simp [z,e₀]
  let α := EtaImages.inverseFiber AddCommGrpCat.{u} ((align p b j).inv ≫ k p b j) z
  have := H R j
  have hiso : IsIso ((inverseImage AddCommGrpCat.{u} ((align p b j).inv ≫ k p b j) ⋙ stalkAb z).map f) :=
    inferInstanceAs (IsIso ((stalkAb z).map ((inverseImage AddCommGrpCat.{u} ((align p b j).inv ≫ k p b j)).map f)))
  rw [← e]
  exact (NatIso.isIso_map_iff α f).mp hiso

lemma localizeOfOpen [QuasiCompact g] [QuasiSeparated g] (n : ℤ)
    (hq : 0 < q) (low : lower s p n q) (hF : n • 𝟙 F = 0)
    (hf : ¬ IsIso (mate s p b g q F))
    (H : ∀ (R : CommRingCat.{u}) (j : Spec R ⟶ U) [IsOpenImmersion j],
      IsIso (mate s p (j ≫ b) (pullback.snd g j) q
        ((inverseImage AddCommGrpCat.{u} (pullback.fst g j)).obj F)) →
      IsIso ((inverseImage AddCommGrpCat.{u} ((align p b j).inv ≫ k p b j)).map (mate s p b g q F))) :
    ∃ (W : Scheme.{u}) (j : W ⟶ U), IsAffine W ∧ IsOpenImmersion j ∧
    let t := pullback.snd g j
    let M := (inverseImage AddCommGrpCat.{u} (pullback.fst g j)).obj F
    ∃ (K : Type u) (_ : Field K) (_ : IsSepClosed K)
      (w : Point (pullback p (j ≫ b)) K)
      (y : (stalkAb w).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p (j ≫ b) t q)).obj M)),
      (stalkAb w).map (cokernel.π (mate s p (j ≫ b) t q M)) y ≠ 0 := by
  by_contra hn
  apply hf
  apply detectAffine
  intro R j _
  apply H R j
  by_contra he
  let G := inverseImage AddCommGrpCat.{u} (pullback.fst g j)
  have := s.add (pullback.fst g j)
  have hk : n • 𝟙 (G.obj F) = 0 := by
    rw [← G.map_id, ← G.map_zsmul, hF, G.map_zero]
  have := (EtaObstruction.result s p n q hq low (j ≫ b) (pullback.snd g j)).1 _ hk
  exact hn ⟨_, j, inferInstance, inferInstance, stalkWitness _ he⟩


section OpenBase
open GeoVolumeTwo.Etale.Derived.Low
variable {W X Y R O : Scheme.{u}}


lemma verticalIso (j : O ⟶ T) {a : W ⟶ O} {r : W ⟶ X} {m : X ⟶ T}
    {t : Y ⟶ W} {z : Y ⟶ R} {i : R ⟶ X}
    (h : a ≫ j = r ≫ m) (h' : t ≫ r = z ≫ i)
    (w : (t ≫ a) ≫ j = z ≫ i ≫ m) (M : AbSheaf O) :
    (IsIso ((homologyFunctor _ (q : ℤ)).map ((s.bc w).app (one M))) ↔
     IsIso ((homologyFunctor _ (q : ℤ)).map ((s.pull i).map ((s.bc h).app (one M))) ≫
       (homologyFunctor _ (q : ℤ)).map ((s.bc h').app ((s.pull a).obj (one M))))) := by
  have E := NatTrans.congr_app (EtaDerived.rectangles s h'.symm h.symm w.symm).2 (one M)
  simp only [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj] at E
  have D := congrArg (homologyFunctor _ (q : ℤ)).map E
  simp only [Functor.map_comp] at D
  rw [D, isIso_comp_right_iff, isIso_comp_left_iff]

lemma openOuter (j : O ⟶ T) {a : W ⟶ O} {r : W ⟶ X} {m : X ⟶ T}
    {t : Y ⟶ W} {z : Y ⟶ R} {i : R ⟶ X}
    (h : IsPullback a r j m) [Etale m] (h' : t ≫ r = z ≫ i)
    (w : (t ≫ a) ≫ j = z ≫ i ≫ m) (M : AbSheaf O)
    (hl : IsIso ((homologyFunctor _ (q : ℤ)).map ((s.bc h').app
      (one ((inverseImage AddCommGrpCat.{u} a).obj M))))) :
    IsIso ((homologyFunctor _ (q : ℤ)).map ((s.bc w).app (one M))) := by
  have := EtaSlice.derivedSquare h _ c s EtaImages.groups.2
  rw [verticalIso s q j h.w h' w, isIso_comp_left_iff]
  let e := pullOne s a M
  have H := congrArg (homologyFunctor _ (q : ℤ)).map ((s.bc h').naturality e.hom)
  rw [Functor.map_comp, Functor.map_comp] at H
  exact (isIso_comp_right_iff _ ((homologyFunctor _ (q : ℤ)).map
    ((s.pull t ⋙ push AddCommGrpCat.{u} c z).map e.hom))).mp (by rw [← H]; infer_instance)

lemma reverseOuter (j : O ⟶ T) {a : W ⟶ O} {r : W ⟶ X} {m : X ⟶ T}
    {u : Y ⟶ O} {z : Y ⟶ R} {i : R ⟶ X} [Etale i] (h : IsPullback a r j m)
    (w : IsPullback u z j (i ≫ m)) (M : AbSheaf O)
    (hl : IsIso ((homologyFunctor _ (q : ℤ)).map ((s.bc w.w).app (one M)))) :
    IsIso ((inverseImage AddCommGrpCat.{u} i).map
      ((homologyFunctor _ (q : ℤ)).map ((s.bc h.w).app (one M)))) := by
  let t := h.lift u (z ≫ i) (by rw [Category.assoc, w.w])
  have e : t ≫ a = u := h.lift_fst ..
  have H : IsPullback t z r i := by
    have hh : IsPullback (t ≫ a) z j (i ≫ m) := by rw [e]; exact w
    exact hh.of_right (h.lift_snd ..) h
  have := EtaSlice.derivedSquare H _ c s EtaImages.groups.2
  have w' : (t ≫ a) ≫ j = z ≫ i ≫ m := by rw [e, w.w]
  have houter : IsIso ((homologyFunctor _ (q : ℤ)).map ((s.bc w').app (one M))) := by
    generalize t ≫ a = u' at e w' ⊢
    subst u'
    exact hl
  rw [verticalIso s q j h.w H.w w', isIso_comp_right_iff] at houter
  have : IsIso ((s.pull i ⋙ homologyFunctor _ (q : ℤ)).map ((s.bc h.w).app (one M))) := houter
  exact EtaSurvivalPieces.viaNatIso (EtaSlice.pullIso _ c s i q).symm ((s.bc h.w).app (one M))

lemma openCompat (j : W ⟶ U) [IsOpenImmersion j]
    (hl : IsIso (mate s p (j ≫ b) (pullback.snd g j) q
        ((inverseImage AddCommGrpCat.{u} (pullback.fst g j)).obj F))) :
    IsIso ((inverseImage AddCommGrpCat.{u} ((align p b j).inv ≫ k p b j)).map (mate s p b g q F)) := by
  let i := (align p b j).inv ≫ k p b j
  have eq : i ≫ vertical p b = vertical p (j ≫ b) ≫ j := by
    unfold i k
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    unfold align
    rw [IsPullback.isoPullback_inv_snd]
  let t := pullback.fst (pullback.snd g j) (vertical p (j ≫ b))
  let z := pullback.snd (pullback.snd g j) (vertical p (j ≫ b))
  have h := IsPullback.of_hasPullback g j
  have H := IsPullback.of_hasPullback (pullback.snd g j) (vertical p (j ≫ b))
  have w : IsPullback (t ≫ pullback.fst g j) z g (i ≫ vertical p b) := by
    rw [eq]
    exact H.paste_horiz h
  have ho : IsIso ((homologyFunctor _ (q : ℤ)).map ((s.bc w.w).app (one F))) := by
    generalize he : i ≫ vertical p b = l' at eq w ⊢
    clear he
    subst l'
    exact openOuter s q g h H.w w.w F hl
  have hi := reverseOuter s q g (IsPullback.of_hasPullback g (vertical p b)) w F ho
  exact hi

theorem localize (n : ℤ) : Specs.GeoVolumeTwo.EtaSurvival.localize s p n q := by
  intro hq low U T b g _ _ F hF hf
  exact localizeOfOpen s p b g q F n hq low hF hf
    (fun _ j _ => openCompat s p b g q F j)
def restrictSource {A : Scheme.{u}} (a : A ⟶ T)
    {M : AbSheaf A} (f : F ⟶ (direct AddCommGrpCat.{u} c a).obj M) :=
  (s.pull (vertical p b)).map
    ((push AddCommGrpCat.{u} c g).map ((singleFunctor _ 0).map f ≫ row s a M) ≫
      (s.comp a g _ rfl).hom.app _)

lemma comparisonRestriction {A : Scheme.{u}} (a : A ⟶ T)
    {M : AbSheaf A} (f : F ⟶ (direct AddCommGrpCat.{u} c a).obj M) :
    mate s p b g q F ≫ (homologyFunctor _ (q : ℤ)).map (restrictD s p b g a f) =
    (homologyFunctor _ (q : ℤ)).map (restrictSource s p b g F a f) ≫
      onPiece s p b g a q M := by
  have H := NatTrans.congr_app (EtaDerived.rectangles s (top p b g a)
    (pullback.condition (f := g) (g := vertical p b)) (outer p b g a)).1 (one M)
  simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
    Functor.comp_obj] at H
  let u := (singleFunctor _ 0).map f ≫ row s a M
  have N := (s.bc (pullback.condition (f := g) (g := vertical p b))).naturality u
  dsimp only [Functor.comp_map, Functor.comp_obj] at N
  change (homologyFunctor _ (q : ℤ)).map ((s.bc (pullback.condition
    (f := g) (g := vertical p b))).app (one F)) ≫ _ = _
  unfold restrictD restrictSource onPiece
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  rw [Functor.map_comp (push _ _ (k p b g)), ← Category.assoc, ← Category.assoc, ← N]
  rw [Category.assoc ((s.pull (vertical p b)).map ((push _ _ g).map u)), H, Functor.map_comp (s.pull (vertical p b))]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rfl

end OpenBase

/-- The representative transported to a standard pullback diagram must
give the same zero test after any further restriction. -/
def compatibleRestriction : Prop :=
  ∀ {X : Scheme.{u}} (a : X ⟶ T) [QuasiCompact a] [QuasiSeparated a],
    survives s p b g a q F v x →
    let M := (inverseImage AddCommGrpCat.{u} a).obj F
    ∃ y : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target
        (comparisonAt s p b (a ≫ g) q)).obj M),
      (stalkAb v).map (cokernel.π (mate s p b (a ≫ g) q M)) y ≠ 0 ∧
      ∀ {Y : Scheme.{u}} (r : Y ⟶ X) [QuasiCompact r] [QuasiSeparated r],
        survives s p b (a ≫ g) r q M v y → survives s p b g (r ≫ a) q F v x

end GeoVolumeTwo.EtaSurvival

namespace GeoVolumeTwo.EtaSurvival
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
open GeoVolumeTwo.Etale.Obstruction GeoVolumeTwo.Etale.Pieces
attribute [local instance] HasDerivedCategory.standard
set_option backward.defeqAttrib.useBackward true
open GeoVolumeTwo.Etale.Derived.Low
set_option maxHeartbeats 1200000
section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

abbrev PlusSh (X : Scheme.{u}) := DerivedCategory.Plus (AbSheaf X)
abbrev Psh (c : continuousChange.{u}) (a : A ⟶ B) := push AddCommGrpCat.{u} c a

def travel {a : A ⟶ B} {b : B ⟶ C} {d : A ⟶ C}
    (h : d = a ≫ b) {X : PlusSh B} {Y : PlusSh A}
    (u : X ⟶ (Psh c a).obj Y) :
    (Psh c b).obj X ⟶ (Psh c d).obj Y :=
  (Psh c b).map u ≫ (s.comp a b d h).hom.app Y

lemma travel_comp {a : A ⟶ B} {b : B ⟶ C} {g : C ⟶ D}
    {d : A ⟶ C} {i : B ⟶ D} {j : A ⟶ D}
    (h : d = a ≫ b) (l : i = b ≫ g) (m : j = a ≫ i) (n : j = d ≫ g)
    {X : PlusSh C} {Y : PlusSh B} {Z : PlusSh A}
    (u : X ⟶ (Psh c b).obj Y) (v : Y ⟶ (Psh c a).obj Z) :
    travel s l u ≫ travel s m v = travel s n (u ≫ travel s h v) := by
  have hn := (s.comp b g i l).hom.naturality v
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  have hc := EtaDerived.compApp s a b g Z d i j h l m
  unfold travel Psh
  simp only [Functor.map_comp, Category.assoc]
  rw [hc, ← Category.assoc ((s.comp b g i l).hom.app _), ← hn, Category.assoc]

def up {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    (w : l ≫ a = d ≫ e) {X : PlusSh C} {Y : PlusSh B}
    (u : X ⟶ (Psh c a).obj Y) :
    (s.pull e).obj X ⟶ (Psh c d).obj ((s.pull l).obj Y) :=
  (s.pull e).map u ≫ (s.bc w).app Y

lemma up_comp {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    {t : E ⟶ G} {r : G ⟶ B} {k : E ⟶ A} {f : G ⟶ C} {z : E ⟶ D}
    (w : l ≫ a = d ≫ e) (w' : t ≫ r = k ≫ l)
    (h : f = r ≫ a) (m : z = k ≫ d) (W : t ≫ f = z ≫ e)
    {X : PlusSh C} {Y : PlusSh B} {Z : PlusSh G}
    (u : X ⟶ (Psh c a).obj Y) (v : Y ⟶ (Psh c r).obj Z) :
    up s w u ≫ travel s m (up s w' v) = up s W (u ≫ travel s h v) := by
  subst f z
  have H := NatTrans.congr_app (EtaDerived.rectangles s w' w W).1 Z
  simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
    Functor.comp_obj] at H
  have hn := (s.bc w).naturality v
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  unfold up travel Psh
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((s.bc w).app Y), ← hn]
  simp only [Category.assoc]
  rw [← Category.assoc ((s.bc w).app _), H]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

def coeff (a : A ⟶ B) (F : AbSheaf B) :=
  (singleFunctor _ 0).map ((s.adj a).unit.app F) ≫
    row s a ((inverseImage AddCommGrpCat.{u} a).obj F)

lemma coeff_eq (a : A ⟶ B) (F : AbSheaf B) :
    coeff s a F = (s.derivedAdj a).homEquiv _ _ (pullOne s a F).hom := by
  have := s.add a
  unfold coeff row pullOne
  erw [← (s.derivedAdj a).homEquiv_naturality_left, ← Category.assoc, EtaLowEdge.oneNat,
    Category.assoc, ← Functor.map_comp, (s.adj a).left_triangle_components,
    CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

lemma lift_coeff {a : A ⟶ B} {r : C ⟶ A} {f : C ⟶ B} (h : f = r ≫ a)
    (F : AbSheaf B) {N : PlusSh C} (v : one F ⟶ (Psh c f).obj N) :
    ∃ u : one ((inverseImage AddCommGrpCat.{u} a).obj F) ⟶ (Psh c r).obj N,
      coeff s a F ≫ travel s h u = v := by
  let y := v ≫ (s.comp r a f h).inv.app N
  obtain ⟨m, hm⟩ := ((s.derivedAdj a).homEquiv _ ((Psh c r).obj N)).surjective y
  refine ⟨(pullOne s a F).inv ≫ m, ?_⟩
  erw [coeff_eq, travel, ← Category.assoc, ← (s.derivedAdj a).homEquiv_naturality_right,
    Iso.hom_inv_id_assoc, hm]
  simp [y]

def route {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    {g : D ⟶ G} {b : A ⟶ G} (w : l ≫ a = d ≫ e) (h : b = d ≫ g)
    {X : PlusSh C} {Y : PlusSh B} (u : X ⟶ (Psh c a).obj Y) :=
  travel s h (up s w u)

lemma route_comp {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    {g : D ⟶ J} {b : A ⟶ J} {p : E ⟶ J}
    {t : E ⟶ G} {r : G ⟶ B} {k : E ⟶ A} {f : G ⟶ C} {z : E ⟶ D}
    (w : l ≫ a = d ≫ e) (w' : t ≫ r = k ≫ l)
    (h : f = r ≫ a) (m : z = k ≫ d) (W : t ≫ f = z ≫ e)
    (hb : b = d ≫ g) (hp : p = k ≫ b) (hp' : p = z ≫ g)
    {X : PlusSh C} {Y : PlusSh B} {Z : PlusSh G}
    (u : X ⟶ (Psh c a).obj Y) (v : Y ⟶ (Psh c r).obj Z) :
    route s w hb u ≫ route s w' hp v = route s W hp' (u ≫ travel s h v) := by
  unfold route
  rw [travel_comp s m hb hp hp', up_comp s w w' h m W]

lemma route_square {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    {t : E ⟶ G} {r : G ⟶ B} {k : E ⟶ A} {f : G ⟶ C} {z : E ⟶ D}
    (w : l ≫ a = d ≫ e) (w' : t ≫ r = k ≫ l)
    (h : f = r ≫ a) (m : z = k ≫ d) (W : t ≫ f = z ≫ e)
    {Y : PlusSh B} {Z : PlusSh G} (v : Y ⟶ (Psh c r).obj Z) :
    (s.bc w).app Y ≫ route s w' m v =
      (s.pull e).map (travel s h v) ≫ (s.bc W).app Z := by
  have H := up_comp s w w' h m W (𝟙 ((Psh c a).obj Y)) v
  unfold up at H
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at H
  exact H
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

lemma transfer {D' : Type*} [Category* D'] {C' : Type*} [Category* C'] [Abelian C']
    (H : D' ⥤ C') (L : C' ⥤ AddCommGrpCat.{u}) {A B M N R : D'}
    {f : A ⟶ B} {g : M ⟶ N} {i : A ⟶ M} {j : B ⟶ N}
    (eq : f ≫ j = i ≫ g) {r : R ⟶ B} {t : R ⟶ N} (hr : r ≫ j = t)
    (x : L.obj (H.obj R))
    (hx : L.map (H.map t ≫ cokernel.π (H.map g)) x ≠ 0) :
    L.map (H.map r ≫ cokernel.π (H.map f)) x ≠ 0 := by
  have w : H.map f ≫ H.map j = H.map i ≫ H.map g := by
    rw [← H.map_comp, eq, H.map_comp]
  let u := cokernel.map _ _ _ _ w
  have hu : cokernel.π (H.map f) ≫ u = H.map j ≫ cokernel.π (H.map g) :=
    cokernel.π_desc _ _ _
  intro he
  apply hx
  rw [← hr, H.map_comp, Category.assoc, ← hu, ← Category.assoc, L.map_comp,
    AddCommGrpCat.comp_apply, he, map_zero]

lemma route_transfer {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    {t : E ⟶ G} {r : G ⟶ B} {k : E ⟶ A} {f : G ⟶ C} {z : E ⟶ D}
    (w : l ≫ a = d ≫ e) (w' : t ≫ r = k ≫ l)
    (h : f = r ≫ a) (m : z = k ≫ d) (W : t ≫ f = z ≫ e)
    {Y : PlusSh B} {Z : PlusSh G} (v : Y ⟶ (Psh c r).obj Z)
    {R : PlusSh D} {y : R ⟶ (Psh c d).obj ((s.pull l).obj Y)}
    {y' : R ⟶ (Psh c z).obj ((s.pull t).obj Z)}
    (hy : y ≫ route s w' m v = y') (q : ℕ) (L : AbSheaf D ⥤ AddCommGrpCat.{u})
    (x : L.obj ((homologyFunctor _ (q : ℤ)).obj R))
    (hx : L.map ((homologyFunctor _ (q : ℤ)).map y' ≫
      cokernel.π ((homologyFunctor _ (q : ℤ)).map ((s.bc W).app Z))) x ≠ 0) :
    L.map ((homologyFunctor _ (q : ℤ)).map y ≫
      cokernel.π ((homologyFunctor _ (q : ℤ)).map ((s.bc w).app Y))) x ≠ 0 :=
  transfer (homologyFunctor _ (q : ℤ)) L (route_square s w w' h m W v) hy x hx

/-- Detection in the comparison cokernel, on an arbitrary model of the square. -/
def detected {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    (w : l ≫ a = d ≫ e) (Y : PlusSh B) (q : ℕ) (L : AbSheaf D ⥤ AddCommGrpCat.{u})
    (x : L.obj ((homologyFunctor _ (q : ℤ)).obj ((Psh c d).obj ((s.pull l).obj Y)))) : Prop :=
  L.map (cokernel.π ((homologyFunctor _ (q : ℤ)).map ((s.bc w).app Y))) x ≠ 0

abbrev send {X Y : PlusSh D} (q : ℕ) (L : AbSheaf D ⥤ AddCommGrpCat.{u})
    (a : X ⟶ Y) :=
  L.map ((homologyFunctor _ (q : ℤ)).map a)

lemma detect_transfer {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    {t : E ⟶ G} {r : G ⟶ B} {k : E ⟶ A} {f : G ⟶ C} {z : E ⟶ D}
    (w : l ≫ a = d ≫ e) (w' : t ≫ r = k ≫ l)
    (h : f = r ≫ a) (m : z = k ≫ d) (W : t ≫ f = z ≫ e)
    {Y : PlusSh B} {Z : PlusSh G} (v : Y ⟶ (Psh c r).obj Z)
    {R : PlusSh D} {y : R ⟶ (Psh c d).obj ((s.pull l).obj Y)}
    {y' : R ⟶ (Psh c z).obj ((s.pull t).obj Z)}
    (hy : y ≫ route s w' m v = y') (q : ℕ) (L : AbSheaf D ⥤ AddCommGrpCat.{u})
    (x : L.obj ((homologyFunctor _ (q : ℤ)).obj R))
    (hx : detected s W Z q L (send q L y' x)) :
    detected s w Y q L (send q L y x) := by
  unfold detected send at hx ⊢
  have h0 := route_transfer s w w' h m W v hy q L x
  simp only [L.map_comp, AddCommGrpCat.comp_apply] at h0
  exact h0 hx
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

/-- A universal restriction with the literal inverse-image coefficients
detects every restriction which factors through its pullback square. -/
lemma detect_direct {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    {g : C ⟶ J} {m : D ⟶ K} {p : K ⟶ J}
    {t : E ⟶ G} {r : G ⟶ B} {f : G ⟶ C} {z : E ⟶ D}
    {b : A ⟶ K} {b' : E ⟶ K} {i : B ⟶ J} {j : G ⟶ J}
    (w : IsPullback l d a e) (W : t ≫ f = z ≫ e)
    (h : f = r ≫ a) (hb : b = d ≫ m) (hb' : b' = z ≫ m)
    (hi : i = a ≫ g) (hj : j = f ≫ g)
    (wi : l ≫ i = b ≫ p) (wj : t ≫ j = b' ≫ p)
    (F : AbSheaf C) {N : PlusSh G} (u : one F ⟶ (Psh c f).obj N)
    (q : ℕ) (L : AbSheaf K ⥤ AddCommGrpCat.{u})
    (x : L.obj ((homologyFunctor _ (q : ℤ)).obj ((Psh c m).obj ((s.pull e).obj (one F)))))
    (hx : detected s wj N q L (send q L (route s W hb' u) x)) :
    detected s wi (one ((inverseImage AddCommGrpCat.{u} a).obj F)) q L
      (send q L (route s w.w hb (coeff s a F)) x) := by
  let k := w.lift (t ≫ r) z (by rw [Category.assoc, ← h, W])
  have hk : t ≫ r = k ≫ l := (w.lift_fst ..).symm
  have hz : z = k ≫ d := (w.lift_snd ..).symm
  have H : b' = k ≫ b := by rw [hb', hz, Category.assoc, hb]
  have H' : j = r ≫ i := by rw [hj, h, Category.assoc, hi]
  obtain ⟨v,hv⟩ := lift_coeff s h F u
  refine detect_transfer s wi hk H' H wj v ?_ q L x hx
  rw [route_comp s w.w hk h hz W hb H hb', hv]

lemma send_comp {X Y Z : PlusSh D} (q : ℕ) (L : AbSheaf D ⥤ AddCommGrpCat.{u})
    (a : X ⟶ Y) (b : Y ⟶ Z) (x : L.obj ((homologyFunctor _ (q : ℤ)).obj X)) :
    send q L b (send q L a x) = send q L (a ≫ b) x := by
  unfold send
  rw [Functor.map_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
end Action

open GeoVolumeTwo.Etale.Obstruction GeoVolumeTwo.Etale.Pieces
section Models
variable {V S U T X : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U) (a : X ⟶ T)

lemma piecePullback : IsPullback (l p b g a) (d p b g a) a (e p b g) := by
  have he : (align p b g).hom ≫ vertical p (g ≫ b) = e p b g :=
    IsPullback.isoPullback_hom_snd _
  have H : IsPullback (𝟙 _) (d p b g a) (pullback.snd a (vertical p (g ≫ b)))
      (align p b g).hom :=
    IsPullback.of_horiz_isIso ⟨by simp [d]⟩
  have t := H.paste_horiz (IsPullback.of_hasPullback a (vertical p (g ≫ b)))
  rw [Category.id_comp, he] at t
  exact t

def transition : pullback (a ≫ g) (vertical p b) ⟶ pullback g (vertical p b) :=
  pullback.lift (e p b (a ≫ g) ≫ a) (k p b (a ≫ g))
    (by rw [Category.assoc]; exact pullback.condition)

lemma transition_snd : k p b (a ≫ g) = transition p b g a ≫ k p b g :=
  (pullback.lift_snd ..).symm

lemma transition_fst : e p b (a ≫ g) ≫ a = transition p b g a ≫ e p b g :=
  (pullback.lift_fst ..).symm

lemma transitionPullback : IsPullback (e p b (a ≫ g)) (transition p b g a) a (e p b g) := by
  have H := IsPullback.of_hasPullback (a ≫ g) (vertical p b)
  rw [show pullback.snd (a ≫ g) (vertical p b) = _ from transition_snd p b g a] at H
  exact H.of_bot (transition_fst p b g a) (IsPullback.of_hasPullback g (vertical p b))
end Models

open GeoVolumeTwo.Etale.Obstruction GeoVolumeTwo.Etale.Pieces
section Connect
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {V S U T X Y : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)
  (q : ℕ) (F : AbSheaf T) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (v : Point (pullback p b) Ω)
  (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F))

lemma survives_detected (a : X ⟶ T) :
    survives s p b g a q F v x ↔
    detected s (outer p b g a) (one ((inverseImage AddCommGrpCat.{u} a).obj F)) q
      (stalkAb v) (send q (stalkAb v)
        (route s (top p b g a) (g := k p b g) rfl (coeff s a F)) x) := by
  unfold survives
  rw [Functor.map_comp, AddCommGrpCat.comp_apply]
  rfl

def standardMap (a : X ⟶ T) :=
  route s (transition_fst p b g a) (transition_snd p b g a) (coeff s a F)

lemma toStandard (a : X ⟶ T) (ha : survives s p b g a q F v x) :
    detected s (pullback.condition (f := a ≫ g) (g := vertical p b))
      (one ((inverseImage AddCommGrpCat.{u} a).obj F)) q (stalkAb v)
      (send q (stalkAb v) (standardMap s p b g F a) x) := by
  rw [survives_detected] at ha
  exact detect_direct s (transitionPullback p b g a) (top p b g a)
    (Category.id_comp a).symm (transition_snd p b g a) rfl (g := g) rfl rfl
    pullback.condition (outer p b g a) F (coeff s a F) q (stalkAb v) x ha

lemma fromComposite (a : X ⟶ T) (r : Y ⟶ X)
    (hr : survives s p b (a ≫ g) r q ((inverseImage AddCommGrpCat.{u} a).obj F) v
      (send q (stalkAb v) (standardMap s p b g F a) x)) :
    survives s p b g (r ≫ a) q F v x := by
  let z := d p b (a ≫ g) r ≫ transition p b g a
  have W : l p b (a ≫ g) r ≫ (r ≫ a) = z ≫ e p b g := by
    unfold z
    rw [Category.assoc (d p b (a ≫ g) r), ← transition_fst, ← Category.assoc (d p b (a ≫ g) r),
      ← top, Category.assoc (l p b (a ≫ g) r)]
  have hp : d p b (a ≫ g) r ≫ k p b (a ≫ g) = z ≫ k p b g := by
    unfold z
    rw [Category.assoc (d p b (a ≫ g) r), ← transition_snd]
  rw [survives_detected] at hr ⊢
  unfold standardMap at hr
  erw [send_comp, route_comp s (transition_fst p b g a) (top p b (a ≫ g) r)
    rfl rfl W (transition_snd p b g a) rfl hp] at hr
  exact detect_direct s (piecePullback p b g (r ≫ a)) W (Category.id_comp (r ≫ a)).symm
    (m := k p b g) rfl hp (g := g) rfl (Category.assoc r a g).symm
    (outer p b g (r ≫ a)) (outer p b (a ≫ g) r) F _ q (stalkAb v) x hr
end Connect

section Connect
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {V S U T X Y : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)
  (q : ℕ) (F : AbSheaf T) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (v : Point (pullback p b) Ω)
  (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F))

lemma restriction_compatibility : compatibleRestriction s p b g q F v x := by
  intro X a _ _ ha
  exact ⟨send q (stalkAb v) (standardMap s p b g F a) x,
    toStandard s p b g q F v x a ha, fun r _ _ => fromComposite s p b g q F v x a r⟩
end Connect

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

def Cartesian {a : A ⟶ B} {X : PlusSh B} {Y : PlusSh A}
    (u : X ⟶ (Psh c a).obj Y) : Prop :=
  IsIso (((s.derivedAdj a).homEquiv _ _).symm u)

lemma cartesian_coeff (a : A ⟶ B) (F : AbSheaf B) : Cartesian s (coeff s a F) := by
  unfold Cartesian
  erw [coeff_eq, Equiv.symm_apply_apply]
  infer_instance

lemma cartesian_up {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    (w : l ≫ a = d ≫ e) {X : PlusSh C} {Y : PlusSh B}
    (u : X ⟶ (Psh c a).obj Y) (hu : Cartesian s u) :
    Cartesian s (up s w u) := by
  let α := (conjugateIsoEquiv ((s.derivedAdj a).comp (s.derivedAdj l))
      ((s.derivedAdj e).comp (s.derivedAdj d))).symm
      (s.comp l a _ rfl ≪≫ (s.comp d e _ w).symm)
  have hn := α.hom.naturality u
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  unfold Cartesian at hu ⊢
  rw [Adjunction.homEquiv_counit] at hu ⊢
  unfold up
  rw [Functor.map_comp, Category.assoc, EtaDerived.bc_counit s w]
  erw [← Category.assoc, hn, Category.assoc, ← (s.pull l).map_comp]
  infer_instance
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

/-- An evaluated derived pushforward commutes with inverse limits, in
element form. The two clauses are joint surjectivity and eventual equality. -/
def PushContinuity (g : A ⟶ B) (F : PlusSh A)
    (H : PlusSh B ⥤ AddCommGrpCat.{u}) : Prop :=
  ∀ {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    (D : I ⥤ Scheme.{u}) [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    (d : Cone D), IsLimit d → ∀ (a : ∀ i, D.obj i ⟶ A)
      [∀ i, QuasiCompact (a i)] [∀ i, QuasiSeparated (a i)] (m : d.pt ⟶ A)
    (tr : ∀ {i j} (r : i ⟶ j), D.map r ≫ a j = a i)
    (leg : ∀ i, d.π.app i ≫ a i = m)
    (M : ∀ i, PlusSh (D.obj i)) (N : PlusSh d.pt)
    (u : ∀ i, F ⟶ (Psh c (a i)).obj (M i)) (v : F ⟶ (Psh c m).obj N),
    (∀ i, Cartesian s (u i)) → Cartesian s v →
    (∀ y : H.obj ((Psh c (m ≫ g)).obj N), ∃ (i : I)
      (w : M i ⟶ (Psh c (d.π.app i)).obj N),
      u i ≫ travel s (leg i).symm w = v ∧
      ∃ z, H.map (travel s (show m ≫ g = d.π.app i ≫ a i ≫ g by
        rw [← Category.assoc, leg]) w) z = y) ∧
    ∀ i (w : M i ⟶ (Psh c (d.π.app i)).obj N),
      u i ≫ travel s (leg i).symm w = v →
      ∀ y z, H.map (travel s (show m ≫ g = d.π.app i ≫ a i ≫ g by
        rw [← Category.assoc, leg]) w) y =
        H.map (travel s (show m ≫ g = d.π.app i ≫ a i ≫ g by
        rw [← Category.assoc, leg]) w) z →
      ∃ (j : I) (r : j ⟶ i), ∀ w' : M i ⟶ (Psh c (D.map r)).obj (M j),
        u i ≫ travel s (tr r).symm w' = u j →
        H.map (travel s (show a j ≫ g = D.map r ≫ a i ≫ g by
          rw [← Category.assoc, tr]) w') y =
        H.map (travel s (show a j ≫ g = D.map r ≫ a i ≫ g by
          rw [← Category.assoc, tr]) w') z

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    {D : I ⥤ Scheme.{u}} (d : Cone D)
    (a : ∀ i, D.obj i ⟶ A) (m : d.pt ⟶ A)
    (tr : ∀ {i j} (r : i ⟶ j), D.map r ≫ a j = a i)
    (leg : ∀ i, d.π.app i ≫ a i = m)
    {U : I → Scheme.{u}} {V : Scheme.{u}} {e : B ⟶ A}
    {l : ∀ i, U i ⟶ D.obj i} {f : ∀ i, U i ⟶ B}
    {l' : V ⟶ d.pt} {f' : V ⟶ B}
    (h : ∀ i, IsPullback (l i) (f i) (a i) e) (h' : IsPullback l' f' m e)

def upperDiagram : I ⥤ Scheme.{u} where
  obj := U
  map {i j} r := (h j).lift (l i ≫ D.map r) (f i)
    (by rw [Category.assoc, tr, (h i).w])
  map_id i := (h i).hom_ext (by simp) (by simp)
  map_comp {i j k} r v := (h k).hom_ext (by simp) (by simp)

def upperCone : Cone (upperDiagram a tr h) where
  pt := V
  π.app i := (h i).lift (l' ≫ d.π.app i) f' (by rw [Category.assoc, leg, h'.w])
  π.naturality i j r := (h j).hom_ext (by simp [upperDiagram]) (by simp [upperDiagram])

omit [Nonempty I] [IsDirected I (· ≥ ·)] in
lemma upperArrow {i j : I} (r : i ⟶ j) :
    IsPullback ((upperDiagram a tr h).map r) (l i) (l j) (D.map r) := by
  apply IsPullback.of_right _ ((h j).lift_fst ..) (h j).flip
  rw [IsPullback.lift_snd, tr]
  exact (h i).flip

def upperLimit (hd : IsLimit d) : IsLimit (upperCone d a m tr leg h h') := by
  have := IsCofiltered.isConnected I
  let α : upperDiagram a tr h ⟶ D := {
    app := l
    naturality := fun i j r => (h j).lift_fst .. }
  refine isLimitOfIsPullbackOfIsConnected α _ d
    { hom := l', w := fun i => ((h i).lift_fst ..).symm } (fun i => ?_) hd
  change IsPullback _ l' (l i) (d.π.app i)
  apply IsPullback.of_right _ ((h i).lift_fst ..) (h i).flip
  rw [IsPullback.lift_snd, leg]
  exact h'.flip
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

lemma image_test {C : Type*} [Category* C] [Abelian C]
    (L : C ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {X Y : C} (f : X ⟶ Y) (x : L.obj Y) :
    L.map (cokernel.π f) x = 0 ↔ ∃ y, L.map f y = x := by
  have := EtaDerived.additiveLex L
  constructor
  · exact (ShortComplex.ab_exact_iff _).mp ((ShortComplex.exact_cokernel f).map L) x
  · rintro ⟨y,rfl⟩
    rw [← AddCommGrpCat.comp_apply, ← L.map_comp, cokernel.condition, L.map_zero]
    rfl

abbrev eval (q : ℕ) (L : AbSheaf K ⥤ AddCommGrpCat.{u}) :=
  homologyFunctor _ (q : ℤ) ⋙ L

lemma send_route {l : A ⟶ B} {a : B ⟶ C} {d : A ⟶ D} {e : D ⟶ C}
    {t : E ⟶ G} {r : G ⟶ B} {k : E ⟶ A} {f : G ⟶ C} {z : E ⟶ D}
    (w : l ≫ a = d ≫ e) (w' : t ≫ r = k ≫ l)
    (h : f = r ≫ a) (m : z = k ≫ d) (W : t ≫ f = z ≫ e)
    {Y : PlusSh B} {Z : PlusSh G} (v : Y ⟶ (Psh c r).obj Z)
    (q : ℕ) (L : AbSheaf D ⥤ AddCommGrpCat.{u})
    (x : (s.pull e ⋙ eval q L).obj ((Psh c a).obj Y)) :
    (eval q L).map (travel s m (up s w' v)) ((eval q L).map ((s.bc w).app Y) x) =
    (eval q L).map ((s.bc W).app Z) ((s.pull e ⋙ eval q L).map (travel s h v) x) := by
  have H := congrArg (eval q L).map (route_square s w w' h m W v)
  simp only [Functor.map_comp] at H
  exact ConcreteCategory.congr_hom H x

lemma send_travel {a : A ⟶ B} {b : B ⟶ C} {g : C ⟶ D}
    {d : A ⟶ C} {i : B ⟶ D} {j : A ⟶ D}
    (h : d = a ≫ b) (l : i = b ≫ g) (m : j = a ≫ i) (n : j = d ≫ g)
    {X : PlusSh C} {Y : PlusSh B} {Z : PlusSh A}
    (u : X ⟶ (Psh c b).obj Y) (v : Y ⟶ (Psh c a).obj Z) (w : X ⟶ (Psh c d).obj Z)
    (hw : u ≫ travel s h v = w)
    (H : PlusSh D ⥤ AddCommGrpCat.{u}) (x : H.obj ((Psh c g).obj X)) :
    H.map (travel s m v) (H.map (travel s l u) x) = H.map (travel s n w) x := by
  rw [← AddCommGrpCat.comp_apply, ← H.map_comp, travel_comp s h l m n, hw]
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

/-- If both evaluated pushforwards commute with limits, a comparison
class which vanishes at the limit must already vanish at one stage. -/
lemma limit_detected {e : B ⟶ A} {g : A ⟶ C} {k : B ⟶ G} {p : G ⟶ C}
    (F : AbSheaf A) (q : ℕ) (L : AbSheaf G ⥤ AddCommGrpCat.{u})
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (src : PushContinuity s g (one F) (s.pull p ⋙ eval q L))
    (tgt : PushContinuity s k ((s.pull e).obj (one F)) (eval q L))
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    (d : Cone D) (hd : IsLimit d)
    (a : ∀ i, D.obj i ⟶ A) [∀ i, QuasiCompact (a i)] [∀ i, QuasiSeparated (a i)]
    (m : d.pt ⟶ A)
    (tr : ∀ {i j} (r : i ⟶ j), D.map r ≫ a j = a i)
    (leg : ∀ i, d.π.app i ≫ a i = m)
    {U : I → Scheme.{u}} {V : Scheme.{u}}
    {l : ∀ i, U i ⟶ D.obj i} {f : ∀ i, U i ⟶ B}
    {l' : V ⟶ d.pt} {f' : V ⟶ B}
    (h : ∀ i, IsPullback (l i) (f i) (a i) e) (h' : IsPullback l' f' m e)
    (W : ∀ i, l i ≫ a i ≫ g = (f i ≫ k) ≫ p) (W' : l' ≫ m ≫ g = (f' ≫ k) ≫ p)
    (x : (eval q L).obj ((Psh c k).obj ((s.pull e).obj (one F))))
    (hx : ∀ i, detected s (W i) (one ((inverseImage AddCommGrpCat.{u} (a i)).obj F)) q L
      ((eval q L).map (route s (h i).w (g := k) rfl (coeff s (a i) F)) x)) :
    detected s W' (one ((inverseImage AddCommGrpCat.{u} m).obj F)) q L
      ((eval q L).map (route s h'.w (g := k) rfl (coeff s m F)) x) := by
  let M (i : I) := one ((inverseImage AddCommGrpCat.{u} (a i)).obj F)
  let N := one ((inverseImage AddCommGrpCat.{u} m).obj F)
  let H := eval q L
  let R := s.pull p ⋙ H
  let Y (i : I) := up s (h i).w (coeff s (a i) F)
  let Z := up s h'.w (coeff s m F)
  let P := upperDiagram a tr h
  let cP := upperCone d a m tr leg h h'
  have hp : IsLimit cP := upperLimit d a m tr leg h h' hd
  have upper {i j : I} (r : i ⟶ j) : P.map r ≫ f j = f i := (h j).lift_snd ..
  have lower (i : I) : cP.π.app i ≫ f i = f' := (h i).lift_snd ..
  have : ∀ {i j} (r : i ⟶ j), IsAffineHom (P.map r) := fun r =>
    MorphismProperty.of_isPullback (P := @IsAffineHom) (upperArrow a tr h r).flip inferInstance
  have : ∀ i, QuasiCompact (f i) := fun i =>
    MorphismProperty.of_isPullback (P := @QuasiCompact) (h i) inferInstance
  have : ∀ i, QuasiSeparated (f i) := fun i =>
    MorphismProperty.of_isPullback (P := @QuasiSeparated) (h i) inferInstance
  have ht := (tgt P cP hp f f' upper lower (fun i => (s.pull (l i)).obj (M i))
    ((s.pull l').obj N) Y Z (fun i => cartesian_up s _ _ (cartesian_coeff s _ F))
    (cartesian_up s _ _ (cartesian_coeff s _ F))).2
  intro hz
  obtain ⟨y, hy⟩ := (image_test L _ _).mp hz
  obtain ⟨i,w,hw,y₀,hy₀⟩ := (src D d hd a m tr leg M N (fun i => coeff s (a i) F)
    (coeff s m F) (fun i => cartesian_coeff s _ F) (cartesian_coeff s _ F)).1 y
  have lv : l' ≫ d.π.app i = cP.π.app i ≫ l i := ((h i).lift_fst ..).symm
  let w' := up s lv w
  have hw' : Y i ≫ travel s (lower i).symm w' = Z := by
    unfold Y Z w'
    rw [up_comp s (h i).w lv (leg i).symm (lower i).symm h'.w, hw]
  have eq : H.map (travel s (show f' ≫ k = cP.π.app i ≫ f i ≫ k by rw [← Category.assoc, lower]) w')
        (H.map ((s.bc (W i)).app (M i)) y₀) =
      H.map (travel s (show f' ≫ k = cP.π.app i ≫ f i ≫ k by rw [← Category.assoc, lower]) w')
        (H.map (travel s (b := k) rfl (Y i)) x) := by
    have h1 : m ≫ g = d.π.app i ≫ a i ≫ g := by rw [← Category.assoc, leg]
    have h2 : f' ≫ k = cP.π.app i ≫ f i ≫ k := by rw [← Category.assoc, lower]
    refine (send_route s (W i) lv h1 h2 W' w q L y₀).trans ?_
    rw [hy₀]
    exact hy.trans (send_travel s (lower i).symm rfl h2 rfl (Y i) w' Z hw' H x).symm
  obtain ⟨j,r,hr⟩ := ht i w' hw' _ _ eq
  obtain ⟨u,hu⟩ := lift_coeff s (tr r).symm F (coeff s (a j) F)
  have lt : l j ≫ D.map r = P.map r ≫ l i := ((h i).lift_fst ..).symm
  have hu' : Y i ≫ travel s (upper r).symm (up s lt u) = Y j := by
    unfold Y
    rw [up_comp s (h i).w lt (tr r).symm (upper r).symm (h j).w, hu]
  have h1 : a j ≫ g = D.map r ≫ a i ≫ g := by rw [← Category.assoc, tr]
  have h2 : f j ≫ k = P.map r ≫ f i ≫ k := by rw [← Category.assoc, upper]
  apply hx j
  apply (image_test L _ _).mpr
  refine ⟨R.map (travel s h1 u) y₀, ?_⟩
  exact (send_route s (W i) lt h1 h2 (W j) u q L y₀).symm.trans
    ((hr _ hu').trans (send_travel s (upper r).symm rfl h2 rfl (Y i) _ (Y j) hu' H x))
end Action

section Connect
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {V S U T X Y : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U)
  (q : ℕ) (F : AbSheaf T) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (v : Point (pullback p b) Ω)
  (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F))

/-- Continuity of higher direct image with inverse-image coefficients,
evaluated by an exact colimit-preserving functor. -/
def PushLaw : Prop :=
  ∀ {A B : Scheme.{u}} (f : A ⟶ B) [QuasiCompact f] [QuasiSeparated f]
    (K : PlusSh A) (M : AbSheaf A), (K ≅ one M) →
    ∀ (L : AbSheaf B ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits L]
      [PreservesColimitsOfSize.{u,u} L] (H : PlusSh B ⥤ AddCommGrpCat.{u}),
      (H ≅ eval q L) → PushContinuity s f K H

lemma survivesLimit [QuasiCompact g] [QuasiSeparated g]
    (hc : PushLaw s q)
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    {D : I ⥤ Scheme.{u}} [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    (d₀ : Cone D) (hd : IsLimit d₀)
    (a : ∀ i, D.obj i ⟶ T) [∀ i, QuasiCompact (a i)] [∀ i, QuasiSeparated (a i)]
    (m : d₀.pt ⟶ T)
    (tr : ∀ {i j} (r : i ⟶ j), D.map r ≫ a j = a i)
    (leg : ∀ i, d₀.π.app i ≫ a i = m)
    (hx : ∀ i, survives s p b g (a i) q F v x) :
    survives s p b g m q F v x := by
  have := s.exactLeft (vertical p b)
  have := (s.adj (vertical p b)).isLeftAdjoint
  let α := EtaSlice.pullIso _ c s (vertical p b) q
  let L := stalkAb v
  let E := inverseImage AddCommGrpCat.{u} (vertical p b)
  let i : s.pull (vertical p b) ⋙ eval q L ≅ eval q (E ⋙ L) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α L ≪≫ Functor.associator _ _ _
  have src : PushContinuity s g (one F) (s.pull (vertical p b) ⋙ eval q L) := hc g (one F) F (Iso.refl _) (E ⋙ L) _ i
  have tgt : PushContinuity s (k p b g) ((s.pull (e p b g)).obj (one F)) (eval q L) := hc (k p b g) _ _ (pullOne s (e p b g) F) L _ (Iso.refl _)
  rw [survives_detected]
  exact limit_detected (e := e p b g) (p := vertical p b) (l := fun i => l p b g (a i)) (f := fun i => d p b g (a i)) s F q L src tgt d₀ hd a m tr leg
    (fun i => piecePullback p b g (a i)) (piecePullback p b g m)
    (fun i => outer p b g (a i)) (outer p b g m) x
    (fun i => (survives_detected s p b g q F v x _).mp (hx i))
lemma fieldOfPush
    [IsAffine U] [QuasiCompact g] [QuasiSeparated g] (n : ℤ)
    (hq : 0 < q) (low : lower s p n q) (hF : n • 𝟙 F = 0)
    (hx : (stalkAb v).map (cokernel.π (mate s p b g q F)) x ≠ 0)
    (hc : PushLaw s q)
    :
    ∃ (E : Type u) (_ : Field E) (a : Spec (.of E) ⟶ T), survives s p b g a q F v x := by
  have : QuasiSeparatedSpace T := quasiSeparatedSpace_of_quasiSeparated g
  apply fieldOfLaws (P := fun {_} a => survives s p b g a q F v x)
  constructor
  · let i := (⊤ : T.IdealSheafData).subschemeι
    have hi : Set.range i = (Set.range (𝟙 T : T ⟶ T))ᶜ := by
      rw [Set.range_eq_empty]
      simp
    refine (EtaSurvivalPieces.result s p n q hq low b g (𝟙 T) i hi F hF v x hx).resolve_right ?_
    intro h'
    obtain ⟨z⟩ := nonemptyPiece s p b g q F v x i h'
    exact isEmptyElim z
  · intro X a
    exact nonemptyPiece s p b g q F v x a
  · intro X O Z a _ _ ha j _ _ i _ hi
    obtain ⟨y,hy,hw⟩ := restriction_compatibility s p b g q F v x a ha
    let G := inverseImage AddCommGrpCat.{u} a
    have := s.add a
    have hk : n • 𝟙 (G.obj F) = 0 := by
      rw [← G.map_id, ← G.map_zsmul, hF, G.map_zero]
    exact (EtaSurvivalPieces.result s p n q hq low b (a ≫ g) j i hi _ hk v y hy).imp (hw j) (hw i)
  · intro I _ _ _ X f _ _ _ tr hf L m _ hp
    have : ∀ {i j : I} (a : i ⟶ j), IsAffineHom ((stages f tr).map a) :=
      fun a => stagesAffine f tr a
    exact survivesLimit s p b g q F v x hc (interCone f tr m hp) (interIsLimit f tr m hp)
      f m (fun {i j} a => (tr i j a.le).choose_spec.2) (interCone_leg f tr m hp) hf

theorem resultOfPush (h : ∀ {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    (q : ℕ), PushLaw s q) : Specs.GeoVolumeTwo.EtaSurvival.result.{u} := by
  intro c s V S p n q
  refine ⟨localize s p q n, ?_⟩
  intro hq low U T _ b g _ _ F hF Ω _ _ v x hx
  exact fieldOfPush s p b g q F v x n hq low hF hx (h s q)
end Connect

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

lemma cartesian_bijective {a : A ⟶ B} {X : PlusSh B} {Y : PlusSh A}
    (u : X ⟶ (Psh c a).obj Y) (hu : Cartesian s u) (Z : PlusSh A) :
    Function.Bijective (fun f : Y ⟶ Z => u ≫ (Psh c a).map f) := by
  let v := ((s.derivedAdj a).homEquiv _ _).symm u
  have : IsIso v := hu
  let E := (Iso.homCongr (asIso v).symm (Iso.refl Z)).trans ((s.derivedAdj a).homEquiv X Z)
  suffices (fun f : Y ⟶ Z => u ≫ (Psh c a).map f) = E from this.symm ▸ E.bijective
  funext f
  change _ = (s.derivedAdj a).homEquiv _ _ (v ≫ f ≫ 𝟙 Z)
  erw [Category.comp_id, (s.derivedAdj a).homEquiv_naturality_right]
  unfold v
  rw [Equiv.apply_symm_apply]

lemma unique_step {a : A ⟶ B} {r : C ⟶ A} {f : C ⟶ B} (h : f = r ≫ a)
    {X : PlusSh B} {Y : PlusSh A} (u : X ⟶ (Psh c a).obj Y) (hu : Cartesian s u)
    {N : PlusSh C} (v : X ⟶ (Psh c f).obj N) :
    ∃! w : Y ⟶ (Psh c r).obj N, u ≫ travel s h w = v := by
  have hb := cartesian_bijective s u hu ((Psh c r).obj N)
  obtain ⟨w,hw⟩ := hb.2 (v ≫ (s.comp r a f h).inv.app N)
  change u ≫ (Psh c a).map w = _ at hw
  refine ⟨w, ?_, ?_⟩
  · dsimp only [travel]
    rw [← Category.assoc, hw, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  · intro z hz
    apply hb.1
    change u ≫ (Psh c a).map z = u ≫ (Psh c a).map w
    rw [hw, ← hz]
    simp [travel]

abbrev pulled (a : A ⟶ B) (F : AbSheaf B) :=
  one ((inverseImage AddCommGrpCat.{u} a).obj F)

def step {a : A ⟶ B} {r : C ⟶ A} {f : C ⟶ B} (h : f = r ≫ a)
    (F : AbSheaf B) : pulled a F ⟶ (Psh c r).obj (pulled f F) :=
  (lift_coeff s h F (coeff s f F)).choose

lemma step_eq {a : A ⟶ B} {r : C ⟶ A} {f : C ⟶ B} (h : f = r ≫ a)
    (F : AbSheaf B) : coeff s a F ≫ travel s h (step s h F) = coeff s f F :=
  (lift_coeff s h F (coeff s f F)).choose_spec

lemma normalized {a : A ⟶ B} {X : PlusSh B} {Y : PlusSh A}
    (F : AbSheaf B) (α : X ≅ one F) (u : X ⟶ (Psh c a).obj Y) (hu : Cartesian s u) :
    ∃ e : pulled a F ≅ Y, coeff s a F ≫ (Psh c a).map e.hom = α.inv ≫ u := by
  let v := ((s.derivedAdj a).homEquiv _ _).symm u
  have : IsIso v := hu
  let e := (pullOne s a F).symm ≪≫ (s.pull a).mapIso α.symm ≪≫ asIso v
  refine ⟨e, ?_⟩
  rw [coeff_eq]
  erw [← (s.derivedAdj a).homEquiv_naturality_right]
  simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Iso.hom_inv_id_assoc]
  erw [(s.derivedAdj a).homEquiv_naturality_left]
  unfold v
  rw [Equiv.apply_symm_apply]
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

lemma travel_nat {a : A ⟶ B} {b : B ⟶ C} {d : A ⟶ C}
    (h : d = a ≫ b) {X Y : PlusSh B} {M N : PlusSh A}
    (u : X ⟶ (Psh c a).obj M) (v : Y ⟶ (Psh c a).obj N)
    (i : X ⟶ Y) (j : M ⟶ N) (w : u ≫ (Psh c a).map j = i ≫ v) :
    travel s h u ≫ (Psh c d).map j = (Psh c b).map i ≫ travel s h v := by
  have hn := (s.comp a b d h).hom.naturality j
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  unfold travel Psh
  rw [Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp, w,
    Functor.map_comp, Category.assoc]

lemma normalize_step {a : A ⟶ B} {r : C ⟶ A} {f : C ⟶ B} (h : f = r ≫ a)
    {X : PlusSh B} {Y : PlusSh A} {N : PlusSh C}
    (F : AbSheaf B) (α : X ≅ one F)
    (u : X ⟶ (Psh c a).obj Y) (v : X ⟶ (Psh c f).obj N)
    (i : pulled a F ≅ Y) (j : pulled f F ≅ N)
    (hi : coeff s a F ≫ (Psh c a).map i.hom = α.inv ≫ u)
    (hj : coeff s f F ≫ (Psh c f).map j.hom = α.inv ≫ v)
    (w : Y ⟶ (Psh c r).obj N) (hw : u ≫ travel s h w = v) :
    step s h F ≫ (Psh c r).map j.hom = i.hom ≫ w := by
  have hu := unique_step s h _ (cartesian_coeff s a F) (α.inv ≫ v)
  apply hu.unique
  · have H := travel_nat s h (step s h F) (step s h F ≫ (Psh c r).map j.hom)
      (𝟙 _) j.hom (Category.id_comp _).symm
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at H
    rw [← H, ← Category.assoc, step_eq, hj]
  · have H := travel_nat s h (i.hom ≫ w) w i.hom (𝟙 _) (by simp)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at H
    rw [H, ← Category.assoc, hi, Category.assoc, hw]
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

open Opposite
variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    {V : I → AddCommGrpCat.{u}} {W : AddCommGrpCat.{u}}
    {D : Iᵒᵖ ⥤ AddCommGrpCat.{u}} {t : Cocone D} (ht : IsColimit t)
    (e : ∀ i, D.obj (op i) ≅ V i) (l : t.pt ≅ W)

include ht in
lemma cover_group (a : ∀ i, V i ⟶ W)
    (ha : ∀ i, (e i).hom ≫ a i = t.ι.app (op i) ≫ l.hom) (x : W) :
    ∃ (i : I) (y : V i), a i y = x := by
  obtain ⟨i,y,hy⟩ := Concrete.isColimit_exists_rep D ht (l.inv x)
  refine ⟨i.unop, (e i.unop).hom y, ?_⟩
  rw [← AddCommGrpCat.comp_apply, ha, AddCommGrpCat.comp_apply, hy]
  exact ConcreteCategory.congr_hom l.inv_hom_id x

include ht in
lemma eventual_group (i : I) (a : V i ⟶ W)
    (ha : (e i).hom ≫ a = t.ι.app (op i) ≫ l.hom) (x y : V i) (hxy : a x = a y) :
    ∃ (j : I) (r : j ⟶ i), ∀ b : V i ⟶ V j,
      (e i).hom ≫ b = D.map r.op ≫ (e j).hom → b x = b y := by
  obtain ⟨x,rfl⟩ := (AddCommGrpCat.epi_iff_surjective (e i).hom).mp
    (inferInstanceAs (Epi (e i).hom)) x
  obtain ⟨y,rfl⟩ := (AddCommGrpCat.epi_iff_surjective (e i).hom).mp
    (inferInstanceAs (Epi (e i).hom)) y
  simp only [← AddCommGrpCat.comp_apply, ha] at hxy
  have hh : t.ι.app (op i) x = t.ι.app (op i) y :=
    (AddCommGrpCat.mono_iff_injective l.hom).mp (inferInstanceAs (Mono l.hom)) hxy
  obtain ⟨j,r,hr⟩ := (ht.eq_iff' _ _).mp hh
  refine ⟨j.unop,r.unop,fun b hb => ?_⟩
  rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply, hb,
    AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
  exact congrArg (e j.unop).hom hr
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}

lemma realize_square {X Y : Type*} [Category* X] [Category* Y]
    {H : X ⥤ AddCommGrpCat.{u}} {L : Y ⥤ AddCommGrpCat.{u}} {R : X ⥤ Y}
    (α : H ≅ R ⋙ L) {A B : Y} {M N M' N' : X}
    (i : A ≅ R.obj M) (j : B ≅ R.obj N)
    (e : M ≅ M') (f : N ≅ N')
    {a : A ⟶ B} {b : M ⟶ N} {b' : M' ⟶ N'}
    (w : i.hom ≫ R.map b = a ≫ j.hom)
    (w' : b ≫ f.hom = e.hom ≫ b') :
    (L.mapIso i ≪≫ (α.app M).symm ≪≫ H.mapIso e).hom ≫ H.map b' =
      L.map a ≫ (L.mapIso j ≪≫ (α.app N).symm ≪≫ H.mapIso f).hom := by
  have h := α.inv.naturality b
  dsimp only [Functor.comp_map] at h
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Category.assoc]
  rw [← H.map_comp, ← w', H.map_comp, ← Category.assoc (α.inv.app _),
    ← h, Category.assoc, ← Category.assoc (L.map i.hom),
    ← L.map_comp, w, L.map_comp, Category.assoc]
end Action

section Action
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C D E G J K : Scheme.{u}}
open Opposite
/-- The relative continuity formula on sheaves, with explicit transition maps. -/
def RelativeFormula (q : ℕ) : Prop :=
  ∀ {A B : Scheme.{u}} (g : A ⟶ B) [QuasiCompact g] [QuasiSeparated g]
    (F : AbSheaf A)
    {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≥ ·)]
    (D : I ⥤ Scheme.{u}) [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    (d : Cone D), IsLimit d → ∀ (a : ∀ i, D.obj i ⟶ A)
      [∀ i, QuasiCompact (a i)] [∀ i, QuasiSeparated (a i)] (m : d.pt ⟶ A)
    (tr : ∀ {i j} (r : i ⟶ j), D.map r ≫ a j = a i)
    (leg : ∀ i, d.π.app i ≫ a i = m),
    let R := homologyFunctor (AbSheaf B) (q : ℤ)
    ∃ (P : Iᵒᵖ ⥤ AbSheaf B) (t : Cocone P)
      (e : ∀ i, P.obj (op i) ≅ R.obj ((Psh c (a i ≫ g)).obj (pulled (a i) F)))
      (l : t.pt ≅ R.obj ((Psh c (m ≫ g)).obj (pulled m F))),
      Nonempty (IsColimit t) ∧
      (∀ {i j} (r : j ⟶ i),
        (e i).hom ≫ R.map (travel s (show a j ≫ g = D.map r ≫ a i ≫ g by
          rw [← Category.assoc, tr]) (step s (tr r).symm F)) = P.map r.op ≫ (e j).hom) ∧
      ∀ i, (e i).hom ≫ R.map (travel s (show m ≫ g = d.π.app i ≫ a i ≫ g by
          rw [← Category.assoc, leg]) (step s (leg i).symm F)) = t.ι.app (op i) ≫ l.hom

lemma push_of_relative (q : ℕ) (hyp : RelativeFormula s q) : PushLaw s q := by
  intro A B g _ _ K F α L _ _ H η I _ _ _ D _ d hd a _ _ m tr leg M N u v hu hv
  obtain ⟨P,t,e,l,⟨ht⟩,he,hl⟩ := hyp g F D d hd a m tr leg
  let R := homologyFunctor (AbSheaf B) (q : ℤ)
  have ht' := isColimitOfPreserves L ht
  choose i hi using fun j => normalized s F α (u j) (hu j)
  obtain ⟨k,hk⟩ := normalized s F α v hv
  let V (j : I) := H.obj ((Psh c (a j ≫ g)).obj (M j))
  let W := H.obj ((Psh c (m ≫ g)).obj N)
  let e' (j : I) : (P ⋙ L).obj (op j) ≅ V j :=
    L.mapIso (e j) ≪≫ (η.app _).symm ≪≫ H.mapIso ((Psh c (a j ≫ g)).mapIso (i j))
  let l' : (L.mapCocone t).pt ≅ W :=
    L.mapIso l ≪≫ (η.app _).symm ≪≫ H.mapIso ((Psh c (m ≫ g)).mapIso k)
  have square (j : I) (w : M j ⟶ (Psh c (d.π.app j)).obj N)
      (hw : u j ≫ travel s (leg j).symm w = v) :
      (e' j).hom ≫ H.map (travel s (show m ≫ g = d.π.app j ≫ a j ≫ g by
        rw [← Category.assoc, leg]) w) = (L.mapCocone t).ι.app (op j) ≫ l'.hom := by
    have hh : m ≫ g = d.π.app j ≫ a j ≫ g := by rw [← Category.assoc, leg]
    exact realize_square (R := R) (L := L) η (e j) l ((Psh c (a j ≫ g)).mapIso (i j))
      ((Psh c (m ≫ g)).mapIso k) (hl j) (travel_nat s hh _ _ _ _
        (normalize_step s (leg j).symm F α (u j) v (i j) k (hi j) hk w hw))
  constructor
  · intro y
    choose w hw using fun j => (unique_step s (leg j).symm (u j) (hu j) v).exists
    obtain ⟨j,z,hz⟩ := cover_group ht' e' l' _ (fun j => square j (w j) (hw j)) y
    exact ⟨j,w j,hw j,z,hz⟩
  · intro j w hw y z hy
    obtain ⟨b,r,hr⟩ := eventual_group ht' e' l' j _ (square j w hw) y z hy
    refine ⟨b,r,fun w' hw' => hr _ ?_⟩
    have hh : a b ≫ g = D.map r ≫ a j ≫ g := by rw [← Category.assoc, tr]
    exact realize_square (R := R) (L := L) η (e j) (e b) ((Psh c (a j ≫ g)).mapIso (i j))
      ((Psh c (a b ≫ g)).mapIso (i b)) (he r) (travel_nat s hh _ _ _ _
        (normalize_step s (tr r).symm F α (u j) (u b) (i j) (i b) (hi j) (hi b) w' hw'))
end Action

lemma resultOfRelative (h : ∀ {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
    (q : ℕ), RelativeFormula s q) : Specs.GeoVolumeTwo.EtaSurvival.result.{u} :=
  resultOfPush fun s q => push_of_relative s q (h s q)

section Relative
open GeoVolumeTwo.Etale.RelativePull
variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {A B C : Scheme.{u}}

/-- The unit equation on sheaves characterizes the derived coefficient map
used for restriction, for transitions and for limit projections alike. -/
lemma derivedLeg_eq_step {a : A ⟶ B} {r : C ⟶ A} {f : C ⟶ B} (h : f = r ≫ a)
    (F : AbSheaf B)
    (φ : (inverseImage AddCommGrpCat.{u} a).obj F ⟶
      (direct AddCommGrpCat.{u} c r).obj ((inverseImage AddCommGrpCat.{u} f).obj F))
    (hφ : (s.adj a).unit.app F ≫ (direct AddCommGrpCat.{u} c a).map φ ≫
      (directComp AddCommGrpCat.{u} c r a f h).hom.app _ = (s.adj f).unit.app F) :
    derivedLeg s r φ = step s h F := by
  apply (unique_step s h _ (cartesian_coeff s a F) (coeff s f F)).unique _ (step_eq s h F)
  have w := (EtaRelativePull.result c s).2 a r f h ((s.adj a).unit.app F) φ
  rw [hφ] at w
  exact w.symm

/-- Transport the relative sheaf colimit with the prescribed coefficient maps. -/
lemma relativeFormula (q : ℕ) : RelativeFormula s q := by
  intro A B g _ _ F I _ _ _ D _ d hd a _ _ m tr leg
  obtain ⟨φ, ψ, P, t, e, l, hφ, hψ, ht, he, hl⟩ :=
    EtaRelativeColimit.result c s q g F D d hd a m tr leg
  refine ⟨P, t, e, l, ht, ?_, ?_⟩
  · intro i j r
    rw [← derivedLeg_eq_step s (tr r).symm F (φ r) (hφ r)]
    exact he r
  · intro i
    rw [← derivedLeg_eq_step s (leg i).symm F (ψ i) (hψ i)]
    exact hl i
end Relative

/-- Affine localization and field detection with the original coefficients. -/
theorem result : Specs.GeoVolumeTwo.EtaSurvival.result.{u} :=
  resultOfRelative fun s q => relativeFormula s q

end GeoVolumeTwo.EtaSurvival
