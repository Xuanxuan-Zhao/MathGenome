import Mathlib.CategoryTheory.Sites.EpiMono
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech
import Mathlib.Algebra.Homology.ShortComplex.Ab
open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Slice
open DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaTorsorCoh
open Etale.Torsors
variable {X : Scheme.{u}} {M N : AbSheaf X} (I : InjectiveResolution M)

def comparisonIso : (C I).homology 1 ≅ H1 M := by
  let a : Low.stalkComplex M ⟶ K I := ObjectProperty.homMk I.ι'
  have ha : IsIso (Q.map a) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso _)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso I.ι')
  have hi : ∀ n, Injective ((K I).obj.X n) := fun n =>
    inferInstanceAs (Injective (I.cochainComplex.X n))
  have := EtaDerived.unitIso (Γ X) (K I)
  exact ((DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 1).app (C I)).symm ≪≫
    (homologyFunctor AddCommGrpCat.{u} 1).mapIso
      (asIso ((Γ X).rightDerivedFunctorPlusUnit.app (K I))) ≪≫
    ((homologyFunctor AddCommGrpCat.{u} 1).mapIso ((derive (Γ X)).mapIso (asIso (Q.map a)))).symm

abbrev cycleClass := (C I).homologyπ 1 ≫ (comparisonIso I).hom

lemma represents_iff (z : (C I).X 1) (h : H1 M) :
    Represents I z h ↔ ∃ y : (C I).cycles 1, (C I).iCycles 1 y = z ∧ cycleClass I y = h := by
  unfold Represents
  dsimp only
  refine exists_congr fun y => and_congr_right fun _ => ?_
  let a : Low.stalkComplex M ⟶ K I := ObjectProperty.homMk I.ι'
  have ha : IsIso (Q.map a) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso _)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso I.ι')
  let e := (homologyFunctor AddCommGrpCat.{u} 1).mapIso ((derive (Γ X)).mapIso (asIso (Q.map a)))
  rw [← ((AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance).eq_iff]
  have eq : (comparisonIso I).hom ≫ e.hom =
      (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 1).inv.app (C I) ≫
        (homologyFunctor AddCommGrpCat.{u} 1).map ((Γ X).rightDerivedFunctorPlusUnit.app (K I)) := by
    unfold comparisonIso
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    erw [Category.assoc, Category.assoc, show e.inv ≫ e.hom = _ from e.inv_hom_id, Category.comp_id]
    rfl
  have aux : e.hom (cycleClass I y) = ((comparisonIso I).hom ≫ e.hom) ((C I).homologyπ 1 y) := rfl
  erw [aux, eq]
  exact eq_comm

lemma represents_surjective (h : H1 M) : ∃ z, Represents I z h := by
  obtain ⟨y,hy⟩ := (AddCommGrpCat.epi_iff_surjective (cycleClass I)).mp inferInstance h
  exact ⟨_, (represents_iff I _ _).2 ⟨y,rfl,hy⟩⟩


lemma represents_unique {z : (C I).X 1} {h k : H1 M}
    (a : Represents I z h) (b : Represents I z k) : h = k := by
  obtain ⟨x,hx,rfl⟩ := (represents_iff I _ _).mp a
  obtain ⟨y,hy,rfl⟩ := (represents_iff I _ _).mp b
  exact congrArg (cycleClass I) (((AddCommGrpCat.mono_iff_injective _).mp
    (inferInstanceAs (Mono ((C I).iCycles 1)))) (hx.trans hy.symm))

lemma represents_neg {z : (C I).X 1} {h : H1 M}
    (a : Represents I z h) : Represents I (-z) (-h) := by
  obtain ⟨x,rfl,rfl⟩ := (represents_iff I _ _).mp a
  exact (represents_iff I _ _).mpr ⟨-x, map_neg _ _, map_neg _ _⟩

lemma represents_sub {z w : (C I).X 1} {h k : H1 M}
    (a : Represents I z h) (b : Represents I w k) : Represents I (z-w) (h-k) := by
  obtain ⟨x,rfl,rfl⟩ := (represents_iff I _ _).mp a
  obtain ⟨y,rfl,rfl⟩ := (represents_iff I _ _).mp b
  exact (represents_iff I _ _).mpr ⟨x-y, map_sub _ _ _, map_sub _ _ _⟩

lemma represents_zero (z : (C I).X 1) :
    Represents I z 0 ↔ ∃ t, (C I).d 0 1 t = z := by
  rw [represents_iff]
  constructor
  · rintro ⟨y,rfl,hy⟩
    let S := ShortComplex.mk ((C I).toCycles 0 1) ((C I).homologyπ 1)
      ((C I).toCycles_comp_homologyπ 0 1)
    have ex : S.Exact := S.exact_of_g_is_cokernel ((C I).homologyIsCokernel 0 1 (by simp))
    have hz : S.g y = 0 := by
      apply (AddCommGrpCat.mono_iff_injective (comparisonIso I).hom).mp inferInstance
      rw [map_zero]
      exact hy
    obtain ⟨t,ht⟩ := S.ab_exact_iff.mp ex y hz
    refine ⟨t, ?_⟩
    rw [← ht, ← (C I).toCycles_i 0 1]
    rfl
  · rintro ⟨t,rfl⟩
    refine ⟨(C I).toCycles 0 1 t, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i]
    · rw [cycleClass, ← ConcreteCategory.comp_apply, ← Category.assoc,
        HomologicalComplex.toCycles_comp_homologyπ, zero_comp]
      rfl

open EtaCech
variable {ι : Type u} {U : X.Etale} (V : ι → Over U)

abbrev el (A : AddCommGrpCat.{u}) : (gen AddCommGrpCat.free ⟶ A) ≃ A :=
  elements AddCommGrpCat.adj A

lemma el_comp {A B : AddCommGrpCat.{u}} (x : gen AddCommGrpCat.free ⟶ A) (f : A ⟶ B) :
    el B (x ≫ f) = f (el A x) := elements_comp AddCommGrpCat.adj x f

lemma glue (hV : Cech.Covers V) (t : ∀ i, Sec M (V i).left)
    (ht : ∀ i j W (f : W ⟶ (V i).left) (g : W ⟶ (V j).left),
      M.obj.map f.op (t i) = M.obj.map g.op (t j)) :
    ∃ x : Sec M U, ∀ i, M.obj.map (V i).hom.op x = t i := by
  obtain ⟨x,hx,_⟩ := M.property.existsUnique_amalgamation_ofArrows
    (fun i => (V i).hom) hV (fun i => (el _).symm (t i)) (by
      intro W i j f g _
      apply (el _).injective
      rw [el_comp, el_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact ht i j W f g)
  refine ⟨el _ x, fun i => ?_⟩
  rw [← el_comp, hx, Equiv.apply_symm_apply]

lemma separated (hV : Cech.Covers V) (x y : Sec M U)
    (h : ∀ i, M.obj.map (V i).hom.op x = M.obj.map (V i).hom.op y) : x = y := by
  apply (el _).symm.injective
  apply M.property.hom_ext_ofArrows (fun i => (V i).hom) hV
  intro i
  apply (el _).injective
  rw [el_comp, el_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]

lemma cech_unique {V : ι → Over (topObj X)} (hV : Cech.Covers V)
    {c : ∀ i j (W : X.Etale), (W ⟶ (V i).left) → (W ⟶ (V j).left) → Sec M W}
    {h k : H1 M} (a : CechImage V c h) (b : CechImage V c k) : h = k := by
  let I := InjectiveResolution.of M
  obtain ⟨t,z,ht,hz,az⟩ := a I
  obtain ⟨s,w,hs,hw,bw⟩ := b I
  obtain ⟨x,hx⟩ := glue (M := I.cochainComplex.X 0) V hV (fun i => t i - s i) (by
    intro i j W f g
    rw [map_sub, map_sub]
    have e := (ht i j W f g).trans (hs i j W f g).symm
    rw [sub_eq_sub_iff_add_eq_add] at e ⊢
    exact (add_comm _ _).trans e.symm)
  apply sub_eq_zero.mp
  apply represents_unique I (represents_sub I az bw)
  apply (represents_zero I _).mpr
  refine ⟨-x, ?_⟩
  rw [map_neg, show -z - -w = -(z - w) by abel]
  apply congrArg Neg.neg
  apply separated (M := I.cochainComplex.X 1) V hV
  intro i
  let d := (I.cochainComplex.d 0 1).hom
  change (I.cochainComplex.X 1).obj.map (V i).hom.op (d.app _ x) = _
  rw [← ConcreteCategory.comp_apply, ← d.naturality, ConcreteCategory.comp_apply,
    hx, map_sub, map_sub, ← hz, ← hw]

variable (P : Torsor M) {V : ι → Over (topObj X)} (s : ∀ i, Pts P (V i).left)

lemma difference_act (i j : ι) (W : X.Etale) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    P.act (difference P V s i j W f g) (res P f (s i)) = res P g (s j) :=
  (Equiv.ofBijective _ (P.principal (res P f (s i)))).apply_symm_apply _

lemma cocycle (i j k : ι) (W : X.Etale)
    (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) (r : W ⟶ (V k).left) :
    difference P V s i j W f g + difference P V s j k W g r =
      difference P V s i k W f r := by
  apply (P.principal (res P f (s i))).injective
  dsimp only
  rw [add_comm, P.add, difference_act, difference_act, difference_act]

structure AffineLift (z : (C I).X 1) where
  val : ∀ U, Pts P U → Sec (I.cochainComplex.X 0) U
  natural : ∀ {U W} (f : W ⟶ U) x,
    (I.cochainComplex.X 0).obj.map f.op (val U x) = val W (res P f x)
  equivariant : ∀ U (a : Sec M U) x,
    val U (P.act a x) = (inc I).hom.app (op U) a + val U x
  boundary : ∀ U (f : U ⟶ topObj X) x,
    (I.cochainComplex.d 0 1).hom.app (op U) (val U x) =
      (I.cochainComplex.X 1).obj.map f.op z

def Realizes (h : H1 M) : Prop :=
  ∀ I : InjectiveResolution M, ∃ z, Represents I z h ∧ Nonempty (AffineLift I P z)

lemma cech_of_realizes {h : H1 M} (a : Realizes P h) :
    CechImage V (difference P V s) (-h) := by
  intro I
  obtain ⟨z,hz,⟨L⟩⟩ := a I
  refine ⟨fun i => L.val _ (s i), z, ?_, fun i => L.boundary _ _ _, represents_neg I hz⟩
  intro i j W f g
  rw [L.natural, L.natural, sub_eq_iff_eq_add, ← L.equivariant, difference_act]

lemma realizes_unique (hV : Cech.Covers V) {h k : H1 M}
    (a : Realizes P h) (b : Realizes P k) (t : ∀ i, Pts P (V i).left) : h = k :=
  neg_injective (cech_unique hV (cech_of_realizes P t a) (cech_of_realizes P t b))

lemma kernel_lift (U : X.Etale) (x : Sec (I.cochainComplex.X 0) U)
    (hx : (I.cochainComplex.d 0 1).hom.app (op U) x = 0) :
    ∃ a : Sec M U, (Torsors.inc I).hom.app (op U) a = x := by
  let E := evalAt U (A := AddCommGrpCat.{u})
  let e := E.mapIso (I.cochainComplexXIso 0 0 rfl)
  let e' := E.mapIso (I.cochainComplexXIso 1 1 rfl)
  have he := I.exact₀.map_of_mono_of_preservesKernel E
    (inferInstanceAs (Mono (I.ι.f 0))) (by dsimp [E]; infer_instance)
  have h : E.map (I.cocomplex.d 0 1) (e.hom x) = 0 := by
    apply (AddCommGrpCat.mono_iff_injective e'.inv).mp inferInstance
    rw [map_zero]
    change E.map (I.cochainComplex.d 0 1) x = 0 at hx
    rw [I.cochainComplex_d 0 1 0 1 rfl rfl, E.map_comp, E.map_comp] at hx
    exact hx
  obtain ⟨a,ha⟩ := (ShortComplex.ab_exact_iff _).mp he (e.hom x) h
  refine ⟨a, ?_⟩
  change E.map (Torsors.inc I) a = x
  change E.map (I.ι.f 0) a = e.hom x at ha
  rw [Torsors.inc, E.map_comp, ConcreteCategory.comp_apply, ha]
  change e.inv (e.hom x) = x
  rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id]
  rfl

variable {I P} {z : (C I).X 1} (L : AffineLift I P z)

lemma AffineLift.injective (U : X.Etale) : Function.Injective (L.val U) := by
  intro x y h
  obtain ⟨a,rfl⟩ := (P.principal x).surjective y
  rw [L.equivariant] at h
  have hi : Mono (Torsors.inc I) := by unfold Torsors.inc; infer_instance
  have hm := (evalAt U (A := AddCommGrpCat.{u})).map_mono (Torsors.inc I)
  have ha : a = 0 := by
    apply (AddCommGrpCat.mono_iff_injective _).mp hm
    rw [map_zero]
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  subst a
  exact (P.zero x).symm

lemma AffineLift.exists_local (U : X.Etale) (f : U ⟶ topObj X) (p : Nonempty (Pts P U))
    (x : Sec (I.cochainComplex.X 0) U)
    (hx : (I.cochainComplex.d 0 1).hom.app (op U) x =
      (I.cochainComplex.X 1).obj.map f.op z) : ∃ y, L.val U y = x := by
  obtain ⟨y⟩ := p
  obtain ⟨a,ha⟩ := kernel_lift I U (x - L.val U y) (by
    rw [map_sub, hx, L.boundary U f, sub_self])
  exact ⟨P.act a y, by rw [L.equivariant,ha,sub_add_cancel]⟩

lemma AffineLift.full (L : AffineLift I P z) (U : X.Etale) (k : U ⟶ topObj X)
    (x : Sec (I.cochainComplex.X 0) U)
    (hx : (I.cochainComplex.d 0 1).hom.app (op U) x =
      (I.cochainComplex.X 1).obj.map k.op z) : ∃ y, L.val U y = x := by
  let A := I.cochainComplex.X 0
  have lift (Y : X.Etale) (f : Y ⟶ U) (p : Nonempty (Pts P Y)) :
      ∃ y, L.val Y y = A.obj.map f.op x := by
    apply L.exists_local Y (f ≫ k) p
    rw [← ConcreteCategory.comp_apply, (I.cochainComplex.d 0 1).hom.naturality,
      ConcreteCategory.comp_apply, hx, op_comp, CategoryTheory.Functor.map_comp]
    rfl
  choose t ht using lift
  have H := (isSheaf_iff_isSheaf_of_type _ _).mp P.carrier.property _ (P.localSections U)
  let S : Sieve U := ⟨fun Y _ => Nonempty (Pts P Y),
    fun p g => p.map (Torsors.res P g)⟩
  let b : Presieve.FamilyOfElements P.carrier.obj S.arrows := fun Y f p => t Y f p
  have hb : b.Compatible := by
    intro Y Z W g h f l p q e
    apply L.injective
    change L.val W (Torsors.res P g (t Y f p)) = L.val W (Torsors.res P h (t Z l q))
    rw [← L.natural, ← L.natural, ht, ht, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← A.obj.map_comp, ← A.obj.map_comp, ← op_comp, ← op_comp, e]
  refine ⟨H.amalgamate b hb, ?_⟩
  apply (el (Sec A U)).symm.injective
  apply A.property.hom_ext ⟨_,P.localSections _⟩
  rintro ⟨Y,f,p⟩
  apply (el _).injective
  rw [el_comp, el_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, L.natural]
  exact (congrArg (L.val Y) (H.isAmalgamation hb f p)).trans (ht Y f p)

lemma realizes_zero {h : H1 M} (a : Realizes P h) :
    h = 0 ↔ Nonempty (Pts P (topObj X)) := by
  let J := InjectiveResolution.of M
  obtain ⟨w,hw,⟨B⟩⟩ := a J
  constructor
  · intro e
    rw [e] at hw
    obtain ⟨x,hx⟩ := (represents_zero J w).mp hw
    obtain ⟨y,_⟩ := B.full _ (𝟙 _) x (by
      rw [op_id, CategoryTheory.Functor.map_id]
      exact hx)
    exact ⟨y⟩
  · rintro ⟨x⟩
    apply represents_unique J hw
    apply (represents_zero J w).mpr
    refine ⟨B.val _ x, ?_⟩
    have eq := B.boundary _ (𝟙 _) x
    rw [op_id, CategoryTheory.Functor.map_id] at eq
    exact eq


def toTop (U : X.Etale) : U ⟶ topObj X :=
  MorphismProperty.Over.homMk U.hom (Category.comp_id _) trivial

lemma invariant_descends (P : Torsor M) (A : AbSheaf X)
    (v : ∀ U, Pts P U → Sec A U)
    (nat : ∀ {U W} (f : W ⟶ U) x, A.obj.map f.op (v U x) = v W (Torsors.res P f x))
    (inv : ∀ U (a : Sec M U) x, v U (P.act a x) = v U x) :
    ∃ t : Sec A (topObj X), ∀ U (f : U ⟶ topObj X) x, A.obj.map f.op t = v U x := by
  let S : X.smallEtaleTopology.Cover (topObj X) := ⟨_, P.localSections _⟩
  have const (U : X.Etale) (x y : Pts P U) : v U x = v U y := by
    obtain ⟨a,ha⟩ := (P.principal y).surjective x
    rw [← ha]
    exact inv U a y
  let p (i : S.Arrow) : Pts P i.Y := Classical.choice i.hf
  let w (i : S.Arrow) := (el _).symm (v i.Y (p i))
  have hw : ∀ ⦃i j : S.Arrow⦄ (r : i.Relation j),
      w i ≫ A.obj.map r.g₁.op = w j ≫ A.obj.map r.g₂.op := by
    intro i j r
    apply (el _).injective
    dsimp only [w]
    rw [el_comp, el_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, nat, nat]
    apply const
  refine ⟨el _ (A.property.amalgamate S w hw), ?_⟩
  intro U f x
  let i : S.Arrow := ⟨U,f,⟨x⟩⟩
  have e := A.property.amalgamate_map S w hw i
  rw [← el_comp]
  exact (congrArg (el _) e).trans ((Equiv.apply_symm_apply _ _).trans (const U _ _))

lemma realizes_single_valued {h k : H1 M} (a : Realizes P h) (b : Realizes P k) : h = k := by
  let J := InjectiveResolution.of M
  obtain ⟨u,hu,⟨B⟩⟩ := a J
  obtain ⟨w,hw,⟨D⟩⟩ := b J
  obtain ⟨t,ht⟩ := invariant_descends P (J.cochainComplex.X 0)
    (fun U x => B.val U x - D.val U x)
    (by intro U W f x; rw [map_sub,B.natural,D.natural])
    (by intro U a x; rw [B.equivariant,D.equivariant,add_sub_add_left_eq_sub])
  apply sub_eq_zero.mp
  apply represents_unique J (represents_sub J hu hw)
  apply (represents_zero J _).mpr
  refine ⟨t, ?_⟩
  let A := J.cochainComplex.X 1
  apply (el (Sec A (topObj X))).symm.injective
  apply A.property.hom_ext ⟨_,P.localSections _⟩
  rintro ⟨U,f,⟨x⟩⟩
  apply (el _).injective
  rw [el_comp, el_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let d := (J.cochainComplex.d 0 1).hom
  change A.obj.map f.op (d.app _ t) = A.obj.map f.op (u-w)
  rw [← ConcreteCategory.comp_apply, ← d.naturality, ConcreteCategory.comp_apply,
    ht U f x, map_sub, map_sub, ← B.boundary U f x, ← D.boundary U f x]

lemma realizes_equivalent {R : Torsor M} {h : H1 M}
    (e : Equivalent P R) (a : Realizes R h) : Realizes P h := by
  obtain ⟨i,hi⟩ := e
  intro J
  obtain ⟨w,hw,⟨B⟩⟩ := a J
  refine ⟨w,hw,⟨{
    val := fun U x => B.val U (i.hom.hom.app (op U) x)
    natural := ?_
    equivariant := ?_
    boundary := fun U f x => B.boundary U f _
  }⟩⟩
  · intro U W f x
    rw [B.natural]
    exact congrArg (B.val W) (NatTrans.naturality_apply i.hom.hom f.op x).symm
  · intro U a x
    rw [hi,B.equivariant]

lemma cech_iff {h k : H1 M} (a : Realizes P h)
    (hV : Cech.Covers V) (t : ∀ i, Pts P (V i).left) :
    CechImage V (difference P V t) k ↔ k = -h := by
  refine ⟨fun b => cech_unique hV b (cech_of_realizes P t a), ?_⟩
  intro e
  rw [e]
  exact cech_of_realizes P t a


lemma toTop_comp {U W : X.Etale} (f : W ⟶ U) : f ≫ toTop U = toTop W := by
  apply MorphismProperty.Over.Hom.ext
  exact MorphismProperty.Over.w f

lemma equivalent_of_equal {R : Torsor M} {h : H1 M}
    (a : Realizes P h) (b : Realizes R h) : Equivalent P R := by
  let J := InjectiveResolution.of M
  obtain ⟨u,hu,⟨B⟩⟩ := a J
  obtain ⟨w,hw,⟨D⟩⟩ := b J
  have hsub := represents_sub J hw hu
  rw [sub_self] at hsub
  obtain ⟨t,ht⟩ := (represents_zero J _).mp hsub
  let A := J.cochainComplex.X 0
  let l (U : X.Etale) := A.obj.map (toTop U).op t
  have dl (U : X.Etale) : (J.cochainComplex.d 0 1).hom.app (op U) (l U) =
      (J.cochainComplex.X 1).obj.map (toTop U).op (w-u) := by
    unfold l
    rw [← ConcreteCategory.comp_apply, (J.cochainComplex.d 0 1).hom.naturality,
      ConcreteCategory.comp_apply, ← ht]
    rfl
  have nl {U W : X.Etale} (f : W ⟶ U) : A.obj.map f.op (l U) = l W := by
    unfold l
    rw [← ConcreteCategory.comp_apply, ← A.obj.map_comp, ← op_comp, toTop_comp]
  have forward (U : X.Etale) (x : Pts P U) : ∃ y, D.val U y = l U + B.val U x := by
    apply D.full U (toTop U)
    rw [map_add,dl,B.boundary U (toTop U),map_sub,sub_add_cancel]
  have backward (U : X.Etale) (y : Pts R U) : ∃ x, B.val U x = D.val U y - l U := by
    apply B.full U (toTop U)
    rw [map_sub,dl,D.boundary U (toTop U),map_sub,sub_sub_cancel]
  choose f hf using forward
  choose g hg using backward
  let e : P.carrier.obj ≅ R.carrier.obj := NatIso.ofComponents (fun U =>
    Equiv.toIso {
      toFun := f U.unop
      invFun := g U.unop
      left_inv := by
        intro x
        apply B.injective
        rw [hg,hf,add_sub_cancel_left]
      right_inv := by
        intro y
        apply D.injective
        rw [hf,hg,add_comm,sub_add_cancel]
    }) (by
      intro U W r
      ext x
      apply D.injective
      change D.val W.unop (f W.unop (Torsors.res P r.unop x)) =
        D.val W.unop (Torsors.res R r.unop (f U.unop x))
      rw [hf, ← D.natural, hf, map_add, nl, B.natural])
  refine ⟨ObjectProperty.isoMk _ e, ?_⟩
  intro U c x
  apply D.injective
  change D.val U (f U (P.act c x)) = D.val U (R.act c (f U x))
  rw [hf, B.equivariant, D.equivariant,hf,add_left_comm]

lemma realizes_iff_equivalent {R : Torsor M} {h k : H1 M}
    (a : Realizes P h) (b : Realizes R k) : h = k ↔ Equivalent P R := by
  constructor
  · rintro rfl
    exact equivalent_of_equal a b
  · intro e
    exact realizes_single_valued a (realizes_equivalent e b)

lemma represents_add {u v : (C I).X 1} {h k : H1 M}
    (a : Represents I u h) (b : Represents I v k) : Represents I (u+v) (h+k) := by
  obtain ⟨x,rfl,rfl⟩ := (represents_iff I _ _).mp a
  obtain ⟨y,rfl,rfl⟩ := (represents_iff I _ _).mp b
  exact (represents_iff I _ _).mpr ⟨x+y, map_add _ _ _, map_add _ _ _⟩

lemma contracted_of_add {R T : Torsor M} {h k : H1 M}
    (a : Realizes P h) (b : Realizes R k) (c : Realizes T (h+k)) : Contracted P R T := by
  let J := InjectiveResolution.of M
  obtain ⟨u,hu,⟨B⟩⟩ := a J
  obtain ⟨v,hv,⟨D⟩⟩ := b J
  obtain ⟨w,hw,⟨E⟩⟩ := c J
  have hsub := represents_sub J hw (represents_add hu hv)
  rw [sub_self] at hsub
  obtain ⟨t,ht⟩ := (represents_zero J _).mp hsub
  let A := J.cochainComplex.X 0
  let l (U : X.Etale) := A.obj.map (toTop U).op t
  have dl (U : X.Etale) : (J.cochainComplex.d 0 1).hom.app (op U) (l U) =
      (J.cochainComplex.X 1).obj.map (toTop U).op (w-(u+v)) := by
    unfold l
    rw [← ConcreteCategory.comp_apply, (J.cochainComplex.d 0 1).hom.naturality,
      ConcreteCategory.comp_apply, ← ht]
    rfl
  have nl {U W : X.Etale} (f : W ⟶ U) : A.obj.map f.op (l U) = l W := by
    unfold l
    rw [← ConcreteCategory.comp_apply, ← A.obj.map_comp, ← op_comp, toTop_comp]
  have forward (U : X.Etale) (x : Pts P U) (y : Pts R U) :
      ∃ r, E.val U r = l U + (B.val U x + D.val U y) := by
    apply E.full U (toTop U)
    rw [map_add,dl,map_add,B.boundary U (toTop U),D.boundary U (toTop U),
      map_sub,map_add,sub_add_cancel]
  choose f hf using forward
  refine ⟨f, ?_, ?_⟩
  · intro U W g x y
    apply E.injective
    rw [← E.natural,hf,hf,map_add,map_add,nl,B.natural,D.natural]
  · intro U a d x y
    apply E.injective
    rw [hf, E.equivariant, B.equivariant,D.equivariant,hf,map_add]
    ac_rfl


lemma zero_of_compatible {h : H1 M} (hz : Represents I z h)
    (S : X.smallEtaleTopology.Cover (topObj X))
    (v : ∀ i : S.Arrow, Sec (I.cochainComplex.X 0) i.Y)
    (hv : ∀ ⦃i j : S.Arrow⦄ (r : i.Relation j),
      (I.cochainComplex.X 0).obj.map r.g₁.op (v i) =
      (I.cochainComplex.X 0).obj.map r.g₂.op (v j))
    (hd : ∀ i : S.Arrow, (I.cochainComplex.d 0 1).hom.app (op i.Y) (v i) =
      (I.cochainComplex.X 1).obj.map i.f.op z) : h = 0 := by
  let A := I.cochainComplex.X 0
  let B := I.cochainComplex.X 1
  let w (i : S.Arrow) := (el _).symm (v i)
  have hw : ∀ ⦃i j : S.Arrow⦄ (r : i.Relation j),
      w i ≫ A.obj.map r.g₁.op = w j ≫ A.obj.map r.g₂.op := by
    intro i j r
    apply (el _).injective
    dsimp only [w]
    rw [el_comp, el_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hv r
  let t := el _ (A.property.amalgamate S w hw)
  have ht (i : S.Arrow) : A.obj.map i.f.op t = v i := by
    unfold t
    rw [← el_comp,A.property.amalgamate_map S w hw i]
    exact Equiv.apply_symm_apply _ _
  apply represents_unique I hz
  apply (represents_zero I _).mpr
  refine ⟨t, ?_⟩
  apply (el (Sec B (topObj X))).symm.injective
  apply B.property.hom_ext S
  intro i
  apply (el _).injective
  rw [el_comp, el_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let d := (I.cochainComplex.d 0 1).hom
  change B.obj.map i.f.op (d.app _ t) = B.obj.map i.f.op z
  rw [← ConcreteCategory.comp_apply, ← d.naturality, ConcreteCategory.comp_apply, ht i]
  exact hd i

lemma realizes_contracted {R T : Torsor M} {h k m : H1 M}
    (a : Realizes P h) (b : Realizes R k) (c : Realizes T m) :
    Contracted P R T ↔ h + k = m := by
  refine ⟨?_, fun e => contracted_of_add a b (e.symm ▸ c)⟩
  rintro ⟨f,nat,eq⟩
  let J := InjectiveResolution.of M
  obtain ⟨u,hu,⟨B⟩⟩ := a J
  obtain ⟨v,hv,⟨D⟩⟩ := b J
  obtain ⟨w,hw,⟨E⟩⟩ := c J
  let S : X.smallEtaleTopology.Cover (topObj X) := ⟨_,X.smallEtaleTopology.intersection_covering
    (P.localSections _) (R.localSections _)⟩
  let x (i : S.Arrow) : Pts P i.Y := Classical.choice i.hf.1
  let y (i : S.Arrow) : Pts R i.Y := Classical.choice i.hf.2
  let l (U : X.Etale) (p : Pts P U) (q : Pts R U) :=
    B.val U p + D.val U q - E.val U (f U p q)
  have nl {U W : X.Etale} (g : W ⟶ U) (p : Pts P U) (q : Pts R U) :
      (J.cochainComplex.X 0).obj.map g.op (l U p q) =
      l W (Torsors.res P g p) (Torsors.res R g q) := by
    unfold l
    rw [map_sub,map_add,B.natural,D.natural,E.natural,nat]
  have const (U : X.Etale) (p p' : Pts P U) (q q' : Pts R U) :
      l U p q = l U p' q' := by
    obtain ⟨r,hr⟩ := (P.principal p').surjective p
    obtain ⟨s,hs⟩ := (R.principal q').surjective q
    subst p q
    dsimp only [l]
    rw [eq,B.equivariant,D.equivariant,E.equivariant,map_add,
      add_add_add_comm,add_sub_add_left_eq_sub]
  apply sub_eq_zero.mp
  apply zero_of_compatible (represents_sub J (represents_add hu hv) hw) S
    (fun i => l i.Y (x i) (y i))
  · intro i j r
    rw [nl,nl]
    apply const
  · intro i
    unfold l
    rw [map_sub,map_add,B.boundary _ i.f,D.boundary _ i.f,E.boundary _ i.f,map_sub,map_add]


/-- A comparison through degree one, with its action on global classes. -/
structure Comparison {M N : AbSheaf X} (f : M ⟶ N)
    (I : InjectiveResolution M) (J : InjectiveResolution N) where
  g : I.cochainComplex.X 0 ⟶ J.cochainComplex.X 0
  r : I.cochainComplex.X 1 ⟶ J.cochainComplex.X 1
  aug : Torsors.inc I ≫ g = f ≫ Torsors.inc J
  comm : g ≫ J.cochainComplex.d 0 1 = I.cochainComplex.d 0 1 ≫ r
  classes : ∀ z h, Represents I z h →
    Represents J (r.hom.app (op (topObj X)) z) ((H AddCommGrpCat.{u} X 1).map f h)

lemma realizes_induced {f : M ⟶ N} {R : Torsor N} {h : H1 M} {k : H1 N}
    {J : InjectiveResolution N} (F : Comparison f I J)
    (a : Realizes P h) (b : Realizes R k) :
    Induced f P R ↔ (H AddCommGrpCat.{u} X 1).map f h = k := by
  obtain ⟨u,hu,⟨B⟩⟩ := a I
  obtain ⟨w,hw,⟨D⟩⟩ := b J
  let A := J.cochainComplex.X 0
  let v : (C J).X 1 := F.r.hom.app (op (topObj X)) u
  let G (U : X.Etale) (x : Pts P U) := F.g.hom.app (op U) (B.val U x)
  have nat {U W : X.Etale} (l : W ⟶ U) (x : Pts P U) :
      A.obj.map l.op (G U x) = G W (Torsors.res P l x) := by
    unfold G
    rw [← ConcreteCategory.comp_apply, ← F.g.hom.naturality, ConcreteCategory.comp_apply,
      B.natural]
  have eq (U : X.Etale) (c : Sec M U) (x : Pts P U) :
      G U (P.act c x) = (Torsors.inc J).hom.app (op U) (f.hom.app (op U) c) + G U x := by
    unfold G
    rw [B.equivariant,map_add]
    exact congrArg (fun q : M ⟶ J.cochainComplex.X 0 => q.hom.app (op U) c +
      G U x) F.aug
  have bd (U : X.Etale) (l : U ⟶ topObj X) (x : Pts P U) :
      (J.cochainComplex.d 0 1).hom.app (op U) (G U x) =
      (J.cochainComplex.X 1).obj.map l.op v := by
    have e := congrArg (fun q : I.cochainComplex.X 0 ⟶ J.cochainComplex.X 1 =>
      q.hom.app (op U) (B.val U x)) F.comm
    refine e.trans ?_
    change F.r.hom.app (op U) ((I.cochainComplex.d 0 1).hom.app (op U) (B.val U x)) = _
    rw [B.boundary U l, ← ConcreteCategory.comp_apply, F.r.hom.naturality]
    rfl
  have hv := F.classes u h hu
  constructor
  · rintro ⟨e,he⟩
    let S : X.smallEtaleTopology.Cover (topObj X) := ⟨_, P.localSections _⟩
    let x (i : S.Arrow) : Pts P i.Y := Classical.choice i.hf
    let t (U : X.Etale) (p : Pts P U) := G U p - D.val U (e.hom.app (op U) p)
    have nt {U W : X.Etale} (l : W ⟶ U) (p : Pts P U) :
        A.obj.map l.op (t U p) = t W (Torsors.res P l p) := by
      unfold t
      rw [map_sub,nat,D.natural]
      exact congrArg (fun y => G W (Torsors.res P l p) - D.val W y)
        (NatTrans.naturality_apply e.hom l.op p).symm
    apply sub_eq_zero.mp
    apply zero_of_compatible (represents_sub J hv hw) S (fun i => t i.Y (x i))
    · intro i j r
      rw [nt,nt]
      obtain ⟨c,hc⟩ := (P.principal (Torsors.res P r.g₂ (x j))).surjective
        (Torsors.res P r.g₁ (x i))
      rw [← hc]
      dsimp only [t]
      rw [eq,he,D.equivariant,add_sub_add_left_eq_sub]
    · intro i
      unfold t
      rw [map_sub,bd _ i.f,D.boundary _ i.f,map_sub]
  · intro hk
    rw [hk] at hv
    have hsub := represents_sub J hw hv
    rw [sub_self] at hsub
    obtain ⟨t,ht⟩ := (represents_zero J _).mp hsub
    let l (U : X.Etale) := A.obj.map (toTop U).op t
    have dl (U : X.Etale) : (J.cochainComplex.d 0 1).hom.app (op U) (l U) =
        (J.cochainComplex.X 1).obj.map (toTop U).op (w-v) := by
      unfold l
      rw [← ConcreteCategory.comp_apply, (J.cochainComplex.d 0 1).hom.naturality,
        ConcreteCategory.comp_apply, show w-v = (C J).d 0 1 t from ht.symm]
      rfl
    have nl {U W : X.Etale} (g : W ⟶ U) : A.obj.map g.op (l U) = l W := by
      unfold l
      rw [← ConcreteCategory.comp_apply, ← A.obj.map_comp, ← op_comp, toTop_comp]
    have forward (U : X.Etale) (x : Pts P U) : ∃ y, D.val U y = l U + G U x := by
      apply D.full U (toTop U)
      rw [map_add,dl,bd U (toTop U),map_sub,sub_add_cancel]
    choose q hq using forward
    let e : P.carrier.obj ⟶ R.carrier.obj := {
      app := fun U => ↾(q U.unop)
      naturality := by
        intro U W r
        ext x
        apply D.injective
        change D.val W.unop (q W.unop (Torsors.res P r.unop x)) =
          D.val W.unop (Torsors.res R r.unop (q U.unop x))
        rw [hq, ← D.natural, hq, map_add, nl, nat]
    }
    refine ⟨ObjectProperty.homMk e, ?_⟩
    intro U c x
    apply D.injective
    change D.val U (q U (P.act c x)) = D.val U (R.act _ (q U x))
    rw [hq, eq, D.equivariant,hq,add_left_comm]

theorem classification_of_lifts (X : Scheme.{u})
    (lift : ∀ (M : AbSheaf X) (P : Torsor M), ∃ h, Realizes P h)
    (fiber : ∀ (M : AbSheaf X) (h : H1 M), ∃ P, Realizes P h)
    (cmp : ∀ (M N : AbSheaf X) (f : M ⟶ N),
      Nonempty (Comparison f (InjectiveResolution.of M) (InjectiveResolution.of N))) :
    Classification X := by
  choose cl hc using lift
  -- The total differential of a local lift is the sum of the restricted
  -- resolution cycle and the included difference cocycle.
  refine ⟨fun M P => -(cl M P), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M h
    obtain ⟨P,hP⟩ := fiber M (-h)
    exact ⟨P, (congrArg Neg.neg (realizes_single_valued (hc M P) hP)).trans (neg_neg h)⟩
  · intro M P R
    rw [neg_inj]
    exact realizes_iff_equivalent (hc M P) (hc M R)
  · intro M P
    rw [neg_eq_zero]
    exact realizes_zero (hc M P)
  · intro M N f P R
    obtain ⟨F⟩ := cmp M N f
    rw [map_neg, neg_inj]
    exact realizes_induced F (hc M P) (hc N R)
  · intro M P R T
    rw [← neg_add, neg_inj]
    exact realizes_contracted (hc M P) (hc M R) (hc M T)
  · exact fun M P _ V hV s _ => cech_iff (hc M P) hV s

end GeoVolumeTwo.EtaTorsorCoh

namespace GeoVolumeTwo.EtaTorsorCoh
open Etale.Torsors
section
variable {X : Scheme.{u}} {M N : AbSheaf X} (I : InjectiveResolution M)
open HomologicalComplex
variable (J : InjectiveResolution N) (f : M ⟶ N)
def liftHom : I.Hom J f :=
  ⟨InjectiveResolution.desc f J I, InjectiveResolution.desc_commutes_zero f J I⟩

abbrev augMap : Low.stalkComplex M ⟶ K I := ObjectProperty.homMk I.ι'
abbrev lifted : K I ⟶ K J := ObjectProperty.homMk (liftHom I J f).hom'
abbrev D1 := homologyFunctor AddCommGrpCat.{u} (1 : ℤ)
abbrev derivedH (X : Scheme.{u}) := Q ⋙ derive (Γ X) ⋙ D1
abbrev mappedLift : C I ⟶ C J := ((Γ X).mapCochainComplexPlus.map (lifted I J f)).hom
abbrev viaUnit : (C I).homology 1 ⟶ (derivedH X).obj (K I) :=
  (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 1).inv.app (C I) ≫
    D1.map ((Γ X).rightDerivedFunctorPlusUnit.app (K I))

lemma aug_nat :
    (H AddCommGrpCat.{u} X 1).map f ≫ (derivedH X).map (augMap J) =
    (derivedH X).map (augMap I) ≫ (derivedH X).map (lifted I J f) := by
  let s : Low.stalkComplex M ⟶ Low.stalkComplex N :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map f)
  have he : s ≫ augMap J = augMap I ≫ lifted I J f := by
    apply (CochainComplex.plus _).ι.map_injective
    exact (liftHom I J f).ι'_comp_hom'.symm
  exact ((derivedH X).map_comp s (augMap J)).symm.trans
    ((congrArg (derivedH X).map he).trans ((derivedH X).map_comp _ _))

lemma via_nat :
    viaUnit I ≫ (derivedH X).map (lifted I J f) =
    homologyMap (mappedLift I J f) 1 ≫ viaUnit J := by
  let l := lifted I J f
  let b := (Γ X).mapCochainComplexPlus.map l
  let e := (DerivedCategory.homologyFunctorFactors AddCommGrpCat.{u} 1).inv
  have h : e.app (C I) ≫ D1.map (Q.map b) =
      homologyMap (mappedLift I J f) 1 ≫ e.app (C J) := (e.naturality b.hom).symm
  have n : D1.map ((Γ X).rightDerivedFunctorPlusUnit.app (K I)) ≫
      (derivedH X).map l =
      D1.map (Q.map b) ≫ D1.map ((Γ X).rightDerivedFunctorPlusUnit.app (K J)) := by
    exact (D1.map_comp _ _).symm.trans
      ((congrArg D1.map ((Γ X).rightDerivedFunctorPlusUnit.naturality l).symm).trans
        (D1.map_comp _ _))
  unfold viaUnit
  rw [Category.assoc,n,← Category.assoc,h,Category.assoc]

/-- The extended resolution map acts on cycles through the natural derived unit. -/
def makeComparison : Comparison f I J where
  g := (liftHom I J f).hom'.f 0
  r := (liftHom I J f).hom'.f 1
  aug := by
    rw [Torsors.inc,Torsors.inc,(liftHom I J f).hom'_f 0 0 rfl,Category.assoc,
      Iso.inv_hom_id_assoc,← Category.assoc,(liftHom I J f).ι_f_zero_comp_hom_f_zero,
      Category.assoc]
    rfl
  comm := (liftHom I J f).hom'.comm 0 1
  classes := by
    rintro z h ⟨y,rfl,hy⟩
    let l := mappedLift I J f
    refine ⟨cyclesMap l 1 y, ?_, ?_⟩
    · rw [← ConcreteCategory.comp_apply, cyclesMap_i]
      rfl
    · change (derivedH X).map (augMap I) h = viaUnit I ((C I).homologyπ 1 y) at hy
      change (derivedH X).map (augMap J) ((H AddCommGrpCat.{u} X 1).map f h) =
        viaUnit J ((C J).homologyπ 1 (cyclesMap (mappedLift I J f) 1 y))
      erw [← ConcreteCategory.comp_apply,aug_nat,ConcreteCategory.comp_apply,hy,
        ← ConcreteCategory.comp_apply,via_nat,ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply ((C I).homologyπ 1),homologyπ_naturality]
      rfl

end
section
variable {X : Scheme.{u}} {M N : AbSheaf X}

lemma free_ext {T : Type u} {A : AddCommGrpCat.{u}} {f g : AddCommGrpCat.free.obj T ⟶ A}
    (h : ∀ x, f (FreeAbelianGroup.of x) = g (FreeAbelianGroup.of x)) : f = g := by
  apply (AddCommGrpCat.adj.homEquiv T A).injective
  ext x
  exact h x

section
variable {D : Type*} [Category* D] (P : D ⥤ Type u) (A : D ⥤ AddCommGrpCat.{u})

def linear (b : ∀ U, P.obj U → A.obj U)
    (nat : ∀ {U V} (f : U ⟶ V) x, A.map f (b U x) = b V (P.map f x)) :
    P ⋙ AddCommGrpCat.free ⟶ A where
  app U := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (b U))
  naturality U V f := by
    apply free_ext
    intro x
    change FreeAbelianGroup.lift (b V) (P.map f <$> FreeAbelianGroup.of x) =
      A.map f (FreeAbelianGroup.lift (b U) (FreeAbelianGroup.of x))
    rw [FreeAbelianGroup.map_of,FreeAbelianGroup.lift_apply_of,
      FreeAbelianGroup.lift_apply_of,nat]

lemma linear_of (b : ∀ U, P.obj U → A.obj U)
    (nat : ∀ {U V} (f : U ⟶ V) x, A.map f (b U x) = b V (P.map f x)) (U) (x : P.obj U) :
    (linear P A b nat).app U (FreeAbelianGroup.of x) = b U x :=
  FreeAbelianGroup.lift_apply_of _ _
end

variable (P : Torsor M)

def pairs : X.Etaleᵒᵖ ⥤ Type u where
  obj U := M.obj.obj U × P.carrier.obj.obj U
  map f := ↾fun x => (M.obj.map f x.1, P.carrier.obj.map f x.2)
  map_id := by intro U; ext x <;> simp
  map_comp := by intro U V W f g; ext x <;> simp

/-- The relation on generators sends (a, x) to [a + x] − [x]. -/
def relation : pairs P ⋙ AddCommGrpCat.free ⟶ P.carrier.obj ⋙ AddCommGrpCat.free :=
  linear _ _ (fun U x => FreeAbelianGroup.of (P.act x.1 x.2) - FreeAbelianGroup.of x.2)
    (by
      intro U V f x
      rw [map_sub]
      change (P.carrier.obj.map f <$> FreeAbelianGroup.of (P.act x.1 x.2)) -
        (P.carrier.obj.map f <$> FreeAbelianGroup.of x.2) = _
      rw [FreeAbelianGroup.map_of,FreeAbelianGroup.map_of]
      exact congrArg (fun y => FreeAbelianGroup.of y - FreeAbelianGroup.of (P.carrier.obj.map f x.2))
        (P.restrict f.unop x.1 x.2))

def weight : pairs P ⋙ AddCommGrpCat.free ⟶ M.obj :=
  linear _ _ (fun _ x => x.1) (by intros; rfl)

lemma relation_of (U) (p : (pairs P).obj U) :
    (relation P).app U (FreeAbelianGroup.of p) =
      FreeAbelianGroup.of (P.act p.1 p.2) - FreeAbelianGroup.of p.2 :=
  FreeAbelianGroup.lift_apply_of (fun q : (pairs P).obj U =>
    FreeAbelianGroup.of (P.act q.1 q.2) - FreeAbelianGroup.of q.2) p

lemma weight_of (U) (p : (pairs P).obj U) :
    (weight P).app U (FreeAbelianGroup.of p) = p.1 :=
  FreeAbelianGroup.lift_apply_of (fun q : (pairs P).obj U => q.1) p

/-- An origin is needed only objectwise to see that the weight kills relations. -/
lemma point_factor (U : X.Etaleᵒᵖ) :
    ∃ l : AddCommGrpCat.free.obj (P.carrier.obj.obj U) ⟶ M.obj.obj U,
      (relation P).app U ≫ l = (weight P).app U := by
  by_cases h : Nonempty (P.carrier.obj.obj U)
  · obtain ⟨x⟩ := h
    let e := Equiv.ofBijective _ (P.principal x)
    refine ⟨AddCommGrpCat.ofHom (FreeAbelianGroup.lift e.symm), ?_⟩
    apply free_ext
    intro p
    refine (congrArg (FreeAbelianGroup.lift e.symm) (relation_of P U p)).trans (Eq.trans ?_ (weight_of P U p).symm)
    rw [map_sub]
    obtain ⟨a,y⟩ := p
    change (FreeAbelianGroup.lift e.symm) (FreeAbelianGroup.of (P.act a y)) -
      (FreeAbelianGroup.lift e.symm) (FreeAbelianGroup.of y) = a
    rw [FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of,sub_eq_iff_eq_add]
    apply e.symm_apply_eq.mpr
    change P.act a y = P.act (a + e.symm y) x
    rw [P.add,show P.act (e.symm y) x = y from e.apply_symm_apply y]
  · refine ⟨0, ?_⟩
    apply free_ext
    exact fun y => (h ⟨y.2⟩).elim

lemma weight_kernel : kernel.ι (relation P) ≫ weight P = 0 := by
  ext U : 2
  obtain ⟨l,hl⟩ := point_factor P U
  have e := NatTrans.congr_app (kernel.condition (relation P)) U
  rw [NatTrans.comp_app,← hl,← Category.assoc]
  rw [NatTrans.comp_app,NatTrans.app_zero] at e
  rw [e,zero_comp,NatTrans.app_zero]

/-- Injectivity of the underlying presheaf follows by the exact sheafification adjunction. -/
lemma extend_weight (N : AbSheaf X) [Injective N] (f : M ⟶ N) :
    ∃ l : P.carrier.obj ⋙ AddCommGrpCat.free ⟶ N.obj, relation P ≫ l = weight P ≫ f.hom := by
  have hi : Injective N.obj :=
    Injective.injective_of_adjoint (sheafificationAdjunction X.smallEtaleTopology _) N
  have h : kernel.ι (relation P) ≫ weight P ≫ f.hom = 0 := by
    rw [← Category.assoc,weight_kernel,zero_comp]
  exact ⟨_,(ShortComplex.exact_kernel (relation P)).comp_descToInjective (weight P ≫ f.hom) h⟩

lemma affine (N : AbSheaf X) [Injective N] (f : M ⟶ N) :
    ∃ v : ∀ U, Pts P U → Sec N U,
      (∀ {U W} (g : W ⟶ U) x, N.obj.map g.op (v U x) = v W (res P g x)) ∧
      ∀ U (a : Sec M U) x, v U (P.act a x) = f.hom.app (op U) a + v U x := by
  obtain ⟨l,hl⟩ := extend_weight P N f
  refine ⟨fun U x => l.app (op U) (FreeAbelianGroup.of x), ?_, ?_⟩
  · intro U W g x
    rw [← ConcreteCategory.comp_apply,← l.naturality,ConcreteCategory.comp_apply]
    exact congrArg (l.app (op W)) (FreeAbelianGroup.map_of (res P g) x)
  · intro U a x
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op U))
      (FreeAbelianGroup.of (α := (pairs P).obj (op U)) (a,x))
    rw [NatTrans.comp_app,NatTrans.comp_app,ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,relation_of,weight_of,map_sub] at h
    exact sub_eq_iff_eq_add.mp h
end
section
variable {X : Scheme.{u}} {M N : AbSheaf X} (I : InjectiveResolution M)

abbrev ev (U : X.Etale) := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op U)

/-- Exactness gives a sheaf epimorphism onto the kernel, hence local lifts. -/
lemma local_lift {A B D : AbSheaf X} {f : A ⟶ B} {g : B ⟶ D} {h : f ≫ g = 0}
    (ex : (ShortComplex.mk f g h).Exact) (U : X.Etale) (x : Sec B U)
    (hx : g.hom.app (op U) x = 0) :
    (⟨fun Y l => ∃ t : Sec A Y, f.hom.app (op Y) t = B.obj.map l.op x,
      by
        rintro Y Z l ⟨t,ht⟩ r
        refine ⟨A.obj.map r.op t, ?_⟩
        rw [← ConcreteCategory.comp_apply,f.hom.naturality,ConcreteCategory.comp_apply,ht,
          op_comp,CategoryTheory.Functor.map_comp]
        rfl⟩ : Sieve U) ∈ X.smallEtaleTopology U := by
  let p := kernel.lift g f h
  have ep : Epi p := ex.epi_kernelLift
  have ls : Sheaf.IsLocallySurjective p := (Sheaf.isLocallySurjective_iff_epi' _ p).mpr ep
  have e := (ShortComplex.exact_kernel g).map_of_mono_of_preservesKernel (ev U)
    (inferInstanceAs (Mono (kernel.ι g))) (by dsimp [ev]; infer_instance)
  obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff _).mp e x hx
  change (kernel.ι g).hom.app (op U) y = x at hy
  apply X.smallEtaleTopology.superset_covering _ (Presheaf.imageSieve_mem
    X.smallEtaleTopology p.hom (U := op U) y)
  intro Y l hl
  obtain ⟨t,ht⟩ := hl
  refine ⟨t, ?_⟩
  have e' : p ≫ kernel.ι g = f := kernel.lift_ι _ _ _
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun q : A ⟶ B => q.hom) e') (op Y)) t
  change (kernel.ι g).hom.app (op Y) (p.hom.app (op Y) t) = f.hom.app (op Y) t at eq
  rw [← eq,ht,← ConcreteCategory.comp_apply,(kernel.ι g).hom.naturality,
    ConcreteCategory.comp_apply,hy]


variable (z : (C I).X 1)
abbrev d0 := (I.cochainComplex.d 0 1).hom
abbrev target (U : X.Etale) := (I.cochainComplex.X 1).obj.map (toTop U).op z

lemma target_nat {U W : X.Etale} (f : W ⟶ U) :
    (I.cochainComplex.X 1).obj.map f.op (target I z U) = target I z W := by
  unfold target
  rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp, ← op_comp,toTop_comp]

/-- Local primitives of the restriction of the given global cocycle. -/
def solutions : Subfunctor ((I.cochainComplex.X 0).obj ⋙ forget AddCommGrpCat.{u}) where
  obj U := {x | (d0 I).app U x = target I z U.unop}
  map {U V} f := by
    intro x hx
    change (d0 I).app U x = _ at hx
    change (d0 I).app V ((I.cochainComplex.X 0).obj.map f x) = _
    rw [← ConcreteCategory.comp_apply,(d0 I).naturality,ConcreteCategory.comp_apply,hx]
    exact target_nat I z f.unop

def solutionSheaf : SetSheaf X := by
  refine ⟨(solutions I z).toFunctor,(isSheaf_iff_isSheaf_of_type _ _).mpr ?_⟩
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj (I.cochainComplex.X 0)).property
  apply ((solutions I z).isSheaf_iff hs).mpr
  intro U s h
  change (d0 I).app U s = target I z U.unop
  apply (I.cochainComplex.X 1).isSeparated _ _ h
  intro Y f hf
  rw [target_nat, ← ConcreteCategory.comp_apply, ← (d0 I).naturality, ConcreteCategory.comp_apply]
  exact hf

lemma local_sol (hz : (C I).d 1 2 z = 0) (U : X.Etale) :
    (⟨fun Y _ => Nonempty ((solutionSheaf I z).obj.obj (op Y)),
      fun h g => h.map ((solutionSheaf I z).obj.map g.op)⟩ : Sieve U) ∈ X.smallEtaleTopology U := by
  have ex := I.cochainComplex.exactAt_of_isLE 0 1
  rw [HomologicalComplex.exactAt_iff' _ 0 _ 2 (by simp) (by simp)] at ex
  have hz' : (I.cochainComplex.d 1 2).hom.app (op U) (target I z U) = 0 := by
    unfold target
    rw [← ConcreteCategory.comp_apply,(I.cochainComplex.d 1 2).hom.naturality,
      ConcreteCategory.comp_apply]
    change (I.cochainComplex.d 1 2).hom.app (op (topObj X)) z = 0 at hz
    rw [hz,map_zero]
  apply X.smallEtaleTopology.superset_covering _ (local_lift (f := I.cochainComplex.d 0 1)
    (g := I.cochainComplex.d 1 2) (h := I.cochainComplex.d_comp_d _ _ _) ex U _ hz')
  rintro Y f ⟨t,ht⟩
  exact ⟨⟨t,ht.trans (target_nat I z f)⟩⟩

lemma inc_d : Torsors.inc I ≫ I.cochainComplex.d 0 1 = 0 := by
  rw [Torsors.inc,I.cochainComplex_d 0 1 0 1 rfl rfl,Category.assoc,Iso.inv_hom_id_assoc,
    ← Category.assoc, I.ι_f_zero_comp_complex_d,zero_comp]

lemma d_inc (U : X.Etale) (a : Sec M U) :
    (d0 I).app (op U) ((Torsors.inc I).hom.app (op U) a) = 0 :=
  congrArg (fun q : M ⟶ I.cochainComplex.X 1 => q.hom.app (op U) a) (inc_d I)

lemma inc_injective (U : X.Etale) :
    Function.Injective ((Torsors.inc I).hom.app (op U)) := by
  have hi : Mono (Torsors.inc I) := by unfold Torsors.inc; infer_instance
  exact (AddCommGrpCat.mono_iff_injective _).mp ((ev U).map_mono (Torsors.inc I))

abbrev Sol (U : X.Etale) := (solutionSheaf I z).obj.obj (op U)
def translate {U : X.Etale} (a : Sec M U) (x : Sol I z U) : Sol I z U :=
  ⟨(Torsors.inc I).hom.app (op U) a + (show Sec (I.cochainComplex.X 0) U from x.val), by
    change (d0 I).app (op U) _ = target I z U
    rw [map_add, d_inc, zero_add]
    exact x.property⟩

def fiberTorsor (hz : (C I).d 1 2 z = 0) : Torsor M where
  carrier := solutionSheaf I z
  localSections := local_sol I z hz
  act := translate I z
  zero := by
    intro U x
    apply Subtype.ext
    change (Torsors.inc I).hom.app (op U) 0 + (show Sec (I.cochainComplex.X 0) U from x.val) = (show Sec (I.cochainComplex.X 0) U from x.val)
    rw [map_zero, zero_add]
  add := by
    intro U a b x
    apply Subtype.ext
    change (Torsors.inc I).hom.app (op U) (a+b) + (show Sec (I.cochainComplex.X 0) U from x.val) =
      (Torsors.inc I).hom.app (op U) a + ((Torsors.inc I).hom.app (op U) b + (show Sec (I.cochainComplex.X 0) U from x.val))
    rw [map_add,add_assoc]
  restrict := by
    intro U W f a x
    apply Subtype.ext
    change (I.cochainComplex.X 0).obj.map f.op ((Torsors.inc I).hom.app (op U) a + (show Sec (I.cochainComplex.X 0) U from x.val)) =
      (Torsors.inc I).hom.app (op W) (M.obj.map f.op a) + (I.cochainComplex.X 0).obj.map f.op (show Sec (I.cochainComplex.X 0) U from x.val)
    rw [map_add,← ConcreteCategory.comp_apply,← (Torsors.inc I).hom.naturality]
    rfl
  principal := by
    intro U x
    constructor
    · intro a b e
      exact inc_injective I U (add_right_cancel (b := (show Sec (I.cochainComplex.X 0) U from x.val)) (congrArg Subtype.val e))
    · intro y
      have h : (d0 I).app (op U) ((show Sec (I.cochainComplex.X 0) U from y.val) - (show Sec (I.cochainComplex.X 0) U from x.val)) = 0 := by
        rw [map_sub,show (d0 I).app (op U) (show Sec (I.cochainComplex.X 0) U from y.val) = target I z U from y.property,
          show (d0 I).app (op U) (show Sec (I.cochainComplex.X 0) U from x.val) = target I z U from x.property,sub_self]
      obtain ⟨a,ha⟩ := kernel_lift I U _ h
      refine ⟨a,Subtype.ext ?_⟩
      exact eq_sub_iff_add_eq.mp ha

def fiberAffine (hz : (C I).d 1 2 z = 0) : AffineLift I (fiberTorsor I z hz) z where
  val U x := (show Sec (I.cochainComplex.X 0) U from x.val)
  natural := by intros; rfl
  equivariant := by intros; rfl
  boundary := by
    intro U f x
    have e : f = toTop U := MorphismProperty.Over.Hom.ext
      ((Category.comp_id f.left).symm.trans (MorphismProperty.Over.w f))
    subst f
    exact x.property
end

variable {X : Scheme.{u}} {M N : AbSheaf X}
    (I : InjectiveResolution M) (P : Torsor M)

lemma closed_of_represents {z : (C I).X 1} {h : H1 M} (a : Represents I z h) :
    (C I).d 1 2 z = 0 := by
  obtain ⟨y,rfl,_⟩ := (represents_iff I _ _).mp a
  rw [← ConcreteCategory.comp_apply,HomologicalComplex.iCycles_d]
  rfl

lemma represents_of_closed {z : (C I).X 1} (hz : (C I).d 1 2 z = 0) :
    ∃ h, Represents I z h := by
  have e : ∃ y : (C I).cycles 1, (C I).iCycles 1 y = z := by
    let B := (C I).sc 1
    have h : (C I).d 1 ((ComplexShape.up ℤ).next 1) z = 0 := by
      rw [show (ComplexShape.up ℤ).next 1 = 2 by simp]
      exact hz
    exact ⟨_, B.abCyclesIso_inv_apply_iCycles ⟨z,h⟩⟩
  obtain ⟨x,hx⟩ := e
  exact ⟨_, (represents_iff I _ _).mpr ⟨x,hx,rfl⟩⟩

lemma affine_closed {z : (C I).X 1} (L : AffineLift I P z) :
    (C I).d 1 2 z = 0 := by
  let A := I.cochainComplex.X 2
  let d := (I.cochainComplex.d 1 2).hom
  change d.app (op (topObj X)) z = 0
  apply A.isSeparated _ _ (P.localSections (topObj X))
  rintro Y g ⟨x⟩
  rw [map_zero, ← ConcreteCategory.comp_apply, ← d.naturality,
    ConcreteCategory.comp_apply, ← L.boundary Y g x]
  exact congrArg (fun q : I.cochainComplex.X 0 ⟶ A => q.hom.app (op Y) (L.val Y x))
    (I.cochainComplex.d_comp_d 0 1 2)

/-- The differential of an affine map to the injective sheaf is invariant under translations. -/
lemma has_affine :
    ∃ (h : H1 M) (z : (C I).X 1), Represents I z h ∧ Nonempty (AffineLift I P z) := by
  obtain ⟨v,nat,eq⟩ := affine P _ (Torsors.inc I)
  obtain ⟨z,hz⟩ := invariant_descends P (I.cochainComplex.X 1)
    (fun U x => (d0 I).app (op U) (v U x))
    (by
      intro U W f x
      rw [← ConcreteCategory.comp_apply, ← (d0 I).naturality,
        ConcreteCategory.comp_apply, nat])
    (by intro U a x; erw [eq,map_add,d_inc,zero_add])
  let L : AffineLift I P z := ⟨v,nat,eq,fun U f x => (hz U f x).symm⟩
  obtain ⟨h,hh⟩ := represents_of_closed I (affine_closed I P L)
  exact ⟨h,z,hh,⟨L⟩⟩

/-- Transport along a comparison above the identity keeps the derived class fixed. -/
lemma transport_lift {z : (C I).X 1} {h : H1 M} (hz : Represents I z h)
    (L : AffineLift I P z) (cmp : ∀ J : InjectiveResolution M, Comparison (𝟙 M) I J) :
    Realizes P h := by
  intro J
  let F := cmp J
  have hc := F.classes z h hz
  rw [CategoryTheory.Functor.map_id] at hc
  refine ⟨_,hc,⟨{
    val := fun U x => F.g.hom.app (op U) (L.val U x)
    natural := ?_
    equivariant := ?_
    boundary := ?_
  }⟩⟩
  · intro U W f x
    rw [← ConcreteCategory.comp_apply,← F.g.hom.naturality,ConcreteCategory.comp_apply,L.natural]
  · intro U a x
    rw [L.equivariant,map_add]
    have e := F.aug
    rw [Category.id_comp] at e
    exact congrArg (fun q : M ⟶ J.cochainComplex.X 0 => q.hom.app (op U) a +
      F.g.hom.app (op U) (L.val U x)) e
  · intro U f x
    have e := congrArg (fun q : I.cochainComplex.X 0 ⟶ J.cochainComplex.X 1 =>
      q.hom.app (op U) (L.val U x)) F.comm
    refine e.trans ?_
    change F.r.hom.app (op U) ((I.cochainComplex.d 0 1).hom.app (op U) (L.val U x)) = _
    rw [L.boundary U f, ← ConcreteCategory.comp_apply,F.r.hom.naturality]
    rfl

theorem classification : Specs.GeoVolumeTwo.EtaTorsorCoh.classification.{u} := by
  intro X
  apply classification_of_lifts X
  · intro M P
    let I := InjectiveResolution.of M
    obtain ⟨h,z,hz,⟨L⟩⟩ := has_affine I P
    exact ⟨h, transport_lift I P hz L (fun J => makeComparison I J (𝟙 M))⟩
  · intro M h
    let I := InjectiveResolution.of M
    obtain ⟨z,hz⟩ := represents_surjective I h
    have hc := closed_of_represents I hz
    exact ⟨fiberTorsor I z hc, transport_lift I _ hz (fiberAffine I z hc)
      (fun J => makeComparison I J (𝟙 M))⟩
  · exact fun M N f => ⟨makeComparison _ _ f⟩

end GeoVolumeTwo.EtaTorsorCoh
