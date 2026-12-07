import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialTransitivity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # The transitivity sequence of relative differentials -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PresheafOfModulesOfCommRing (Derivation Derivation')

namespace SchemeFoundations.DifferentialTransitivity

universe u

set_option backward.isDefEq.respectTransparency false

variable {X Y S T : Scheme.{u}}

section Constants

variable {M : X.Modules} {h : X ⟶ T} (D : Derivation M.val h.c)

/-- The ring of sections on which the derivation vanishes. -/
private def constants (U : X.Opensᵒᵖ) : Subring (X.presheaf.obj U) where
  carrier := {b | D.d b = 0}
  zero_mem' := D.d.map_zero
  one_mem' := D.d_one U
  add_mem' {a b} ha hb := by
    change D.d a = 0 at ha
    change D.d b = 0 at hb
    change D.d (a + b) = 0
    calc
      D.d (a + b) = D.d a + D.d b := D.d.map_add a b
      _ = 0 := by rw [ha, hb, add_zero]
  neg_mem' {a} ha := by
    change D.d a = 0 at ha
    change D.d (-a) = 0
    calc
      D.d (-a) = -D.d a := D.d.map_neg a
      _ = 0 := by rw [ha, neg_zero]
  mul_mem' {a b} ha hb := by
    change D.d a = 0 at ha
    change D.d b = 0 at hb
    change D.d (a * b) = 0
    calc
      D.d (a * b) = a • D.d b + b • D.d a := D.d_mul a b
      _ = 0 := by rw [ha, hb, smul_zero, smul_zero, add_zero]

private def constantsPresheaf : X.carrier.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of (constants D U)
  map {U V} i := CommRingCat.ofHom <|
    ((X.presheaf.map i).hom.comp (constants D U).subtype).codRestrict
      (constants D V) fun b ↦ by
      have hb := b.property
      change D.d b.val = 0 at hb
      change D.d (X.presheaf.map i b.val) = 0
      calc
        D.d (X.presheaf.map i b.val) = M.val.map i (D.d b.val) := D.d_map i b.val
        _ = 0 := by rw [hb, map_zero]
  map_id U := by
    ext b
    exact (congrArg (fun k : X.presheaf.obj U ⟶ X.presheaf.obj U ↦ k b.val)
      (X.presheaf.map_id U))
  map_comp {U V W} i j := by
    ext b
    exact (congrArg (fun k : X.presheaf.obj U ⟶ X.presheaf.obj W ↦ k b.val)
      (X.presheaf.map_comp i j))

/-- Compatible local constants glue since the derivation of their gluing is locally zero. -/
private def constantsSheaf : X.carrier.Sheaf CommRingCat.{u} := by
  refine ⟨constantsPresheaf D, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr ?_⟩
  intro ι U s hs
  let t (i : ι) : Γ(X, U i) := (s i).val
  have ht : TopCat.Presheaf.IsCompatible X.presheaf U t := by
    intro i j
    exact congrArg Subtype.val (hs i j)
  obtain ⟨b, hb, hu⟩ := X.sheaf.existsUnique_gluing U t ht
  have hbD : D.d b = 0 := by
    let F : X.carrier.Sheaf Ab := ⟨M.presheaf, M.isSheaf⟩
    refine F.eq_of_locally_eq U (D.d b) 0 fun i ↦ ?_
    change M.val.map (Opens.leSupr U i).op (D.d b) = M.val.map _ 0
    calc
      M.val.map (Opens.leSupr U i).op (D.d b) =
          D.d (X.presheaf.map (Opens.leSupr U i).op b) := (D.d_map (Opens.leSupr U i).op b).symm
      _ = D.d (t i) := congrArg D.d (hb i)
      _ = M.val.map (Opens.leSupr U i).op 0 := (s i).property.trans (map_zero _).symm
  refine ⟨⟨b, hbD⟩, fun i ↦ Subtype.ext (hb i), fun c hc ↦ Subtype.ext (hu c.val ?_)⟩
  exact fun i ↦ congrArg Subtype.val (hc i)

private def constantsInclusion : constantsSheaf D ⟶ X.sheaf :=
  ⟨{ app U := CommRingCat.ofHom (constants D U).subtype
     naturality _ _ _ := by ext; rfl }⟩

end Constants

private abbrev ringAdjunction (f : X ⟶ Y) :=
  TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base

private lemma relativeStructureMap_adj (f : X ⟶ Y) :
    (ringAdjunction f).unit.app Y.sheaf ≫
      (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).map
        (show (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj Y.sheaf ⟶ X.sheaf
          from ⟨relativeStructureMap f⟩) =
      (show Y.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf
        from ⟨f.c⟩) := by
  exact ((ringAdjunction f).homEquiv _ _).apply_symm_apply _

/-- A relative derivation kills the pullback of every section on the target. -/
private def onPreimage (f : X ⟶ Y) {M : X.Modules}
    (D : Derivation' M.val (relativeStructureMap f)) : Derivation M.val f.c where
  d := D.d
  d_mul := D.d_mul
  d_map := D.d_map
  d_app {V} b := by
    let a := (((ringAdjunction f).unit.app Y.sheaf).hom.app V) b
    have he := congrArg (fun k : Y.sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf ↦ k.hom.app V b)
      (relativeStructureMap_adj f)
    change (relativeStructureMap f).app _ a = f.c.app V b at he
    exact (congrArg D.d he).symm.trans (D.d_app a)

/-- Vanishing on pulled-back sections implies vanishing on the inverse image ring sheaf. -/
private def relativeOfVanishing (f : X ⟶ Y) {h : X ⟶ T} {M : X.Modules}
    (D : Derivation M.val h.c)
    (vanishes : ∀ (V : Y.Opensᵒᵖ) (b : Y.presheaf.obj V), D.d (f.c.app V b) = 0) :
    Derivation' M.val (relativeStructureMap f) where
  d := D.d
  d_mul := D.d_mul
  d_map := D.d_map
  d_app {U} b := by
    -- Factor the structure map through the sheaf of constants using adjunction.
    let lift : Y.sheaf ⟶
        (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj (constantsSheaf D) :=
      ⟨{ app V := CommRingCat.ofHom ((f.c.app V).hom.codRestrict _ (vanishes V))
         naturality V W i := by
           ext a
           exact Subtype.ext (NatTrans.naturality_apply f.c i a) }⟩
    let lift' := ((ringAdjunction f).homEquiv _ _).symm lift
    have eqLift : lift' ≫ constantsInclusion D =
        (show (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj Y.sheaf ⟶ X.sheaf
          from ⟨relativeStructureMap f⟩) := by
      apply ((ringAdjunction f).homEquiv _ _).injective
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
      rw [Adjunction.homEquiv_unit, relativeStructureMap_adj]
      rfl
    have he := congrArg (fun k : (TopCat.Sheaf.pullback CommRingCat.{u} f.base).obj
      Y.sheaf ⟶ X.sheaf ↦ k.hom.app U b) eqLift
    change (lift'.hom.app U b).val = (relativeStructureMap f).app U b at he
    exact (congrArg D.d he).symm.trans (lift'.hom.app U b).property

private lemma hom_ext {f : X ⟶ Y} {M : X.Modules} {p q : relativeDifferentials f ⟶ M}
    (eq : ∀ (U : X.Opensᵒᵖ) (b : X.presheaf.obj U),
      p.val.app U ((relativeDifferential f).d b) =
        q.val.app U ((relativeDifferential f).d b)) : p = q := by
  let D := (relativeDifferential f).postcomp q.val
  obtain ⟨k, _, hk⟩ := relativeDifferential_isUniversal f M D
  have hp : (relativeDifferential f).postcomp p.val = D := by
    ext U b
    exact eq U b
  exact (hk p hp).trans (hk q rfl).symm

private def descend {f : X ⟶ Y} {M : X.Modules}
    (D : Derivation' M.val (relativeStructureMap f)) : relativeDifferentials f ⟶ M :=
  (relativeDifferential_isUniversal f M D).exists.choose

private lemma descend_d {f : X ⟶ Y} {M : X.Modules}
    (D : Derivation' M.val (relativeStructureMap f)) (U : X.Opensᵒᵖ) (b : X.presheaf.obj U) :
    (descend D).val.app U ((relativeDifferential f).d b) = D.d b :=
  Derivation.congr_d (relativeDifferential_isUniversal f M D).exists.choose_spec b

private def pushDerivation (f : X ⟶ Y) (g : Y ⟶ S) :
    Derivation ((Scheme.Modules.pushforward f).obj (relativeDifferentials (f ≫ g))).val g.c
    where
  d {V} := ((relativeDifferential (f ≫ g)).d (X := (Opens.map f.base).op.obj V)).comp
    (f.c.app V).hom.toAddMonoidHom
  d_mul {V} a b := by
    change (relativeDifferential (f ≫ g)).d (f.c.app V (a * b)) = _
    rw [map_mul]
    exact (relativeDifferential (f ≫ g)).d_mul _ _
  d_map {V W} i b := by
    change (relativeDifferential (f ≫ g)).d (f.c.app W (Y.presheaf.map i b)) =
      (relativeDifferentials (f ≫ g)).val.map ((Opens.map f.base).op.map i)
        ((relativeDifferential (f ≫ g)).d (f.c.app V b))
    calc
      _ = (relativeDifferential (f ≫ g)).d
            (X.presheaf.map ((Opens.map f.base).op.map i) (f.c.app V b)) :=
        congrArg (relativeDifferential (f ≫ g)).d (NatTrans.naturality_apply f.c i b)
      _ = _ := (relativeDifferential (f ≫ g)).d_map _ _
  d_app {W} a :=
    (onPreimage (f ≫ g) (relativeDifferential (f ≫ g))).d_app a

private def firstAdjoint (f : X ⟶ Y) (g : Y ⟶ S) :
    relativeDifferentials g ⟶ (Scheme.Modules.pushforward f).obj (relativeDifferentials (f ≫ g)) :=
  descend (relativeOfVanishing g (pushDerivation f g) (fun _ a ↦ (pushDerivation f g).d_app a))

private lemma firstAdjoint_d (f : X ⟶ Y) (g : Y ⟶ S) (V : Y.Opensᵒᵖ)
    (b : Y.presheaf.obj V) :
    (firstAdjoint f g).val.app V ((relativeDifferential g).d b) =
      (relativeDifferential (f ≫ g)).d (f.c.app V b) :=
  descend_d _ V b

private def firstMap (f : X ⟶ Y) (g : Y ⟶ S) :
    (Scheme.Modules.pullback f).obj (relativeDifferentials g) ⟶ relativeDifferentials (f ≫ g) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (firstAdjoint f g)

private def secondMap (f : X ⟶ Y) (g : Y ⟶ S) :
    relativeDifferentials (f ≫ g) ⟶ relativeDifferentials f :=
  descend (relativeOfVanishing (f ≫ g) (onPreimage f (relativeDifferential f))
    (fun _ b ↦ (onPreimage f (relativeDifferential f)).d_app (g.c.app _ b)))

private lemma secondMap_d (f : X ⟶ Y) (g : Y ⟶ S) (U : X.Opensᵒᵖ)
    (b : X.presheaf.obj U) :
    (secondMap f g).val.app U ((relativeDifferential (f ≫ g)).d b) =
      (relativeDifferential f).d b :=
  descend_d _ U b

private lemma firstMap_adj_comp (f : X ⟶ Y) (g : Y ⟶ S)
    {M : X.Modules} (k : relativeDifferentials (f ≫ g) ⟶ M) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (firstMap f g ≫ k) =
      firstAdjoint f g ≫ (Scheme.Modules.pushforward f).map k := by
  rw [Adjunction.homEquiv_naturality_right]
  exact congrArg (· ≫ (Scheme.Modules.pushforward f).map k)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply _)

private lemma firstMap_comp_apply (f : X ⟶ Y) (g : Y ⟶ S)
    {M : X.Modules} (k : relativeDifferentials (f ≫ g) ⟶ M)
    (V : Y.Opensᵒᵖ) (b : Y.presheaf.obj V) :
    ((firstAdjoint f g ≫ (Scheme.Modules.pushforward f).map k).val.app V)
        ((relativeDifferential g).d b) =
      k.val.app ((Opens.map f.base).op.obj V) ((relativeDifferential (f ≫ g)).d (f.c.app V b)) :=
  congrArg (k.val.app ((Opens.map f.base).op.obj V)) (firstAdjoint_d f g V b)

private lemma firstMap_comp_secondMap (f : X ⟶ Y) (g : Y ⟶ S) :
    firstMap f g ≫ secondMap f g = 0 := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have h : firstAdjoint f g ≫ (Scheme.Modules.pushforward f).map (secondMap f g) = 0 := by
    apply hom_ext
    intro V b
    exact (firstMap_comp_apply f g (secondMap f g) V b).trans
      ((secondMap_d f g _ _).trans ((onPreimage f (relativeDifferential f)).d_app b))
  have hz : adj.homEquiv (relativeDifferentials g) (relativeDifferentials f) 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  apply (adj.homEquiv _ _).injective
  exact (firstMap_adj_comp f g _).trans (h.trans hz.symm)

/-- Maps annihilating the first map classify derivations relative to the intermediate scheme. -/
private lemma secondMap_isCokernel (f : X ⟶ Y) (g : Y ⟶ S) :
    Nonempty (IsColimit (CokernelCofork.ofπ (secondMap f g) (firstMap_comp_secondMap f g))) := by
  refine ⟨Cofork.IsColimit.mk' _ fun s ↦ ?_⟩
  let M := s.pt
  let k : relativeDifferentials (f ≫ g) ⟶ M := s.π
  have hk : firstMap f g ≫ k = 0 := CokernelCofork.condition s
  let D := (onPreimage (f ≫ g) (relativeDifferential (f ≫ g))).postcomp k.val
  have vanishes (V : Y.Opensᵒᵖ) (b : Y.presheaf.obj V) : D.d (f.c.app V b) = 0 := by
    let adj := Scheme.Modules.pullbackPushforwardAdjunction f
    have hz : adj.homEquiv (relativeDifferentials g) M 0 = 0 := by
      rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
    have h : firstAdjoint f g ≫ (Scheme.Modules.pushforward f).map k = 0 :=
      (firstMap_adj_comp f g k).symm.trans
        ((congrArg (adj.homEquiv _ _) hk).trans hz)
    exact (firstMap_comp_apply f g k V b).symm.trans
      (congrArg (fun s : relativeDifferentials g ⟶ (Scheme.Modules.pushforward f).obj M ↦
        s.val.app V ((relativeDifferential g).d b)) h)
  let E := relativeOfVanishing f D vanishes
  refine ⟨descend E, ?_, ?_⟩
  · apply hom_ext
    intro U b
    exact (congrArg ((descend E).val.app U) (secondMap_d f g U b)).trans (descend_d E U b)
  · intro m hm
    apply hom_ext
    intro U b
    exact (congrArg (m.val.app U) (secondMap_d f g U b)).symm.trans
      ((congrArg (fun s : relativeDifferentials (f ≫ g) ⟶ M ↦
        s.val.app U ((relativeDifferential (f ≫ g)).d b)) hm).trans (descend_d E U b).symm)

/-- The normalized transitivity sequence is right exact for an arbitrary tower. -/
theorem right_exact_conditional : Specs.SchemeFoundations.DifferentialTransitivity.right_exact.{u} := by
  intro X Y S f g
  refine ⟨firstMap f g, secondMap f g, firstMap_comp_secondMap f g, ?_,
    fun U b ↦ secondMap_d f g (op U) b, ?_⟩
  · intro V b
    have e := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).apply_symm_apply
      (firstAdjoint f g)
    exact (congrArg (fun k : relativeDifferentials g ⟶ (Scheme.Modules.pushforward f).obj
      (relativeDifferentials (f ≫ g)) ↦ k.val.app (op V) ((relativeDifferential g).d b)) e).trans
      (firstAdjoint_d f g (op V) b)
  · exact (ShortComplex.exact_and_epi_g_iff_g_is_cokernel _).mpr (secondMap_isCokernel f g)

end SchemeFoundations.DifferentialTransitivity

universe v8_closure_25a5bfba05b3df43_u0
theorem _root_.«SchemeFoundations».«DifferentialTransitivity».«right_exact» : _root_.«Specs».«SchemeFoundations».«DifferentialTransitivity».«right_exact».{v8_closure_25a5bfba05b3df43_u0} :=
  @_root_.«SchemeFoundations».«DifferentialTransitivity».«right_exact_conditional».{v8_closure_25a5bfba05b3df43_u0}
