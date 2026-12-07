import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialSheaf
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-! # Relative differentials on schemes -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CategoryTheory.Functor (whiskerLeft)
open PresheafOfModulesOfCommRing (Derivation')
open PresheafOfModulesOfCommRing.DifferentialsConstruction

namespace SchemeFoundations

universe u

export Specs.SchemeFoundations.RelativeDifferentialSheaf
  (inverseImageStructurePresheaf relativeStructureMap relativeDifferentialsPresheaf
    exteriorPowerPresheaf exteriorProduct LocalFrame IsLocallyFreeOfRank)

open Specs.SchemeFoundations.RelativeDifferentialSheaf (sheafifyModules)

variable {X S : Scheme.{u}}

/-- The sheaf of relative Kähler differentials. -/
def relativeDifferentials (f : X ⟶ S) : X.Modules :=
  Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentials f

/-- The canonical relative derivation on the structure sheaf. -/
def relativeDifferential (f : X ⟶ S) :
    Derivation' (relativeDifferentials f).val (relativeStructureMap f) :=
  Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferential f

/-- The sheaf of exterior powers of a sheaf of modules. -/
def exteriorPower (M : X.Modules) (n : ℕ) : X.Modules :=
  Specs.SchemeFoundations.RelativeDifferentialSheaf.exteriorPower M n

/-- The sheaf of relative differential forms of degree `n`. -/
def relativeDifferentialForms (f : X ⟶ S) (n : ℕ) : X.Modules :=
  exteriorPower (relativeDifferentials f) n

set_option backward.isDefEq.respectTransparency false in
/-- Module maps out of the relative differential sheaf classify relative derivations. -/
theorem relativeDifferential_isUniversal (f : X ⟶ S) (M : X.Modules)
    (D : Derivation' M.val (relativeStructureMap f)) :
    ∃! g : relativeDifferentials f ⟶ M, (relativeDifferential f).postcomp g.val = D := by
  let e : (relativeDifferentials f ⟶ M) ≃ (relativeDifferentialsPresheaf f ⟶ M.val) :=
    PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
  let d := derivation' (relativeStructureMap f)
  let h := isUniversal' (relativeStructureMap f)
  have hg (g : relativeDifferentials f ⟶ M) :
      (relativeDifferential f).postcomp g.val = d.postcomp (e g) := by
    have he : e g =
        PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
          (𝟙 ((sheafifyModules X).obj (relativeDifferentialsPresheaf f))) ≫ g.val := by
      let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
      have hcomp := adj.homEquiv_naturality_right
        (𝟙 ((sheafifyModules X).obj (relativeDifferentialsPresheaf f))) g
      rw [Category.id_comp] at hcomp
      exact hcomp.symm
    rw [he]
    rfl
  refine ⟨e.symm (h.desc D), ?_, ?_⟩
  · change (relativeDifferential f).postcomp (e.symm (h.desc D)).val = D
    rw [hg, e.apply_symm_apply, h.fac]
  · intro g hg'
    change (relativeDifferential f).postcomp g.val = D at hg'
    apply e.injective
    rw [e.apply_symm_apply]
    apply h.postcomp_injective
    rw [h.fac, ← hg, hg']

private def topExteriorPowerBasis {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (b : Module.Basis (Fin n) R M) : Module.Basis (Fin 1) R (⋀[R]^n M) := by
  let s := Set.powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)
  letI : Unique (Set.powersetCard (Fin n) n) :=
    ⟨⟨s⟩, fun t ↦ by
      apply Subtype.ext
      have ht : t.val = Finset.univ :=
        Finset.eq_univ_of_card t.val (t.property.trans (Fintype.card_fin n).symm)
      have hs : s.val = Finset.univ :=
        Finset.eq_univ_of_card s.val (s.property.trans (Fintype.card_fin n).symm)
      exact ht.trans hs.symm⟩
  exact (b.exteriorPower n).reindex (Equiv.ofUnique _ _)

private lemma topExteriorPowerBasis_apply {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {n : ℕ} (b : Module.Basis (Fin n) R M) (j : Fin 1) :
    topExteriorPowerBasis b j = _root_.exteriorPower.ιMulti R n b := by
  rw [topExteriorPowerBasis, Module.Basis.reindex_apply, _root_.exteriorPower.basis_apply,
    _root_.exteriorPower.ιMulti_family]
  let idOrder := (OrderIso.refl (Fin n)).toOrderEmbedding
  change _root_.exteriorPower.ιMulti R n (b ∘
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofFinEmbEquiv idOrder))) = _
  rw [Equiv.symm_apply_apply]
  rfl


open Specs.SchemeFoundations.RelativeDifferentialSheaf (exteriorPowerMap_apply_mk)

set_option backward.isDefEq.respectTransparency false in
private lemma exteriorPowerPresheaf_map_mk (P : X.PresheafOfModules) (n : ℕ)
    {V W : X.Opensᵒᵖ} (i : V ⟶ W) (v : Fin n → P.obj V) :
    (exteriorPowerPresheaf (R := X.presheaf) P n).map i
      (ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) P V) v) =
    ModuleCat.exteriorPower.mk
      (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) P W) (fun k ↦ P.map i (v k)) :=
  exteriorPowerMap_apply_mk (X.presheaf.map i) n (P.map i) v

set_option backward.isDefEq.respectTransparency false in
private def exteriorPowerPresheafZeroIso (P : X.PresheafOfModules) :
    exteriorPowerPresheaf (R := X.presheaf) P 0 ≅ PresheafOfModules.unit X.ringCatSheaf.obj :=
  PresheafOfModules.isoMk
    (fun U ↦ ModuleCat.exteriorPower.iso₀
      (PresheafOfModulesOfCommRing.obj (R := X.presheaf) P U))
    (fun {U V} i ↦ by
      apply ModuleCat.exteriorPower.hom_ext
      apply ModuleCat.AlternatingMap.ext
      intro v
      let b (W : X.Opensᵒᵖ) := ModuleCat.exteriorPower.iso₀
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) P W)
      change (b V).hom ((exteriorPowerPresheaf (R := X.presheaf) P 0).map i
        (ModuleCat.exteriorPower.mk v)) = (PresheafOfModules.unit X.ringCatSheaf.obj).map i
          ((b U).hom (ModuleCat.exteriorPower.mk v))
      calc
        _ = (b V).hom (ModuleCat.exteriorPower.mk (fun k ↦ P.map i (v k))) :=
          congrArg (fun x ↦ (b V).hom x) (exteriorPowerPresheaf_map_mk P 0 i v)
        _ = (1 : X.ringCatSheaf.obj.obj V) :=
          ModuleCat.exteriorPower.iso₀_hom_apply
            (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) P V)
            (fun k ↦ P.map i (v k))
        _ = _ := (PresheafOfModules.unit_map_one (R := X.ringCatSheaf.obj) i).symm.trans
          (congrArg (fun x ↦ (PresheafOfModules.unit X.ringCatSheaf.obj).map i x)
            (ModuleCat.exteriorPower.iso₀_hom_apply
              (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) P U) v).symm))

set_option backward.isDefEq.respectTransparency false in
private def exteriorPowerPresheafOneIso (P : X.PresheafOfModules) :
    exteriorPowerPresheaf (R := X.presheaf) P 1 ≅ P :=
  PresheafOfModules.isoMk
    (fun U ↦ ModuleCat.exteriorPower.iso₁
      (PresheafOfModulesOfCommRing.obj (R := X.presheaf) P U))
    (fun {U V} i ↦ by
      apply ModuleCat.exteriorPower.hom_ext
      apply ModuleCat.AlternatingMap.ext
      intro v
      let b (W : X.Opensᵒᵖ) := ModuleCat.exteriorPower.iso₁
        (PresheafOfModulesOfCommRing.obj (R := X.presheaf) P W)
      change (b V).hom ((exteriorPowerPresheaf (R := X.presheaf) P 1).map i
        (ModuleCat.exteriorPower.mk v)) = P.map i ((b U).hom (ModuleCat.exteriorPower.mk v))
      calc
        _ = (b V).hom (ModuleCat.exteriorPower.mk (fun k ↦ P.map i (v k))) :=
          congrArg (fun x ↦ (b V).hom x) (exteriorPowerPresheaf_map_mk P 1 i v)
        _ = _ := by
          dsimp only [b]
          simp only [ModuleCat.exteriorPower.iso₁_hom_apply])

set_option backward.isDefEq.respectTransparency false in
/-- The zeroth exterior power is the structure module. -/
def exteriorPowerZeroIso (M : X.Modules) : exteriorPower M 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  (sheafifyModules X).mapIso (exteriorPowerPresheafZeroIso M.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit X.ringCatSheaf)

set_option backward.isDefEq.respectTransparency false in
/-- The first exterior power is canonically the original module. -/
def exteriorPowerOneIso (M : X.Modules) : exteriorPower M 1 ≅ M :=
  (sheafifyModules X).mapIso (exteriorPowerPresheafOneIso M.val) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app
      (show SheafOfModules X.ringCatSheaf from M)

set_option backward.isDefEq.respectTransparency false in
private theorem sheafificationUnit_bijective_on_open (P : X.PresheafOfModules)
    (U : X.Opens) (hP : Presheaf.IsSheaf ((Opens.grothendieckTopology X).over U)
      ((Over.forget U).op ⋙ P.presheaf)) (V : Over U) :
    Function.Bijective
      ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
        (𝟙 ((sheafifyModules X).obj P))).app (op V.left)) := by
  let J := Opens.grothendieckTopology X
  let K := J.over U
  let F := Over.forget U
  let Q : Sheaf J Ab := (SheafOfModules.toSheaf _).obj ((sheafifyModules X).obj P)
  let G : Sheaf K Ab := ⟨F.op ⋙ P.presheaf, hP⟩
  let H : Sheaf K Ab := (F.sheafPushforwardContinuous Ab K J).obj Q
  let j : G ⟶ H := ⟨whiskerLeft F.op (CategoryTheory.toSheafify J P.presheaf)⟩
  have hi : Sheaf.IsLocallyInjective j :=
    Presheaf.isLocallyInjective_whisker K J F (CategoryTheory.toSheafify J P.presheaf)
  have hs : Sheaf.IsLocallySurjective j :=
    Presheaf.isLocallySurjective_whisker K J F (CategoryTheory.toSheafify J P.presheaf)
  have : IsIso j := (Sheaf.isLocallyBijective_iff_isIso j).mp ⟨hi, hs⟩
  have hj : IsIso ((sheafToPresheaf K Ab).map j) := inferInstance
  exact (ConcreteCategory.isIso_iff_bijective (j.hom.app (op V))).mp
    ((NatTrans.isIso_iff_isIso_app _).mp hj (op V))

set_option backward.isDefEq.respectTransparency false in
private def presheafIsoOfRankOneBasis {C : Type*} [Category C] {R : Cᵒᵖ ⥤ RingCat.{u}}
    (P : PresheafOfModules.{u} R)
    (B : ∀ V, Module.Basis (Fin 1) (R.obj V) (P.obj V))
    (hmap : ∀ {V W} (i : V ⟶ W), P.map i (B V 0) = B W 0) :
    PresheafOfModules.unit R ≅ P := by
  let e (V : Cᵒᵖ) : (PresheafOfModules.unit R).obj V ≅ P.obj V :=
    ((Module.Basis.singleton (Fin 1) (R.obj V)).equiv (B V) (Equiv.refl _)).toModuleIso
  have he (V : Cᵒᵖ) : (e V).hom (1 : R.obj V) = B V 0 := by
    change ((Module.Basis.singleton (Fin 1) (R.obj V)).equiv (B V) (Equiv.refl _)) 1 = _
    simpa only [Module.Basis.singleton_apply, Equiv.refl_apply] using
      (Module.Basis.singleton (Fin 1) (R.obj V)).equiv_apply (b' := B V) 0 (Equiv.refl _)
  refine PresheafOfModules.isoMk e (fun {V W} i ↦ ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (e W).hom ((PresheafOfModules.unit R).map i (1 : R.obj V)) =
    P.map i ((e V).hom (1 : R.obj V))
  rw [PresheafOfModules.unit_map_one, he, he]
  exact (hmap i).symm

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Wedges of an ordered local frame form the canonical rank-one determinant frame. -/
theorem exteriorPower_hasDeterminantFrame (M : X.Modules) (U : X.Opens) (n : ℕ)
    (b : LocalFrame M U n) :
    ∃ c : LocalFrame (exteriorPower M n) U 1, ∀ V : Over U,
      c.basis V 0 = exteriorProduct M n V.left (b.basis V) := by
  let J := Opens.grothendieckTopology X
  let R := X.ringCatSheaf.over U
  let P := exteriorPowerPresheaf (R := X.presheaf) M.val n
  let P' := (PresheafOfModules.pushforward₀ (Over.forget U) X.ringCatSheaf.obj).obj P
  let B (V : (Over U)ᵒᵖ) : Module.Basis (Fin 1) (R.obj.obj V) (P'.obj V) :=
    topExteriorPowerBasis (R := X.presheaf.obj (op V.unop.left)) (b.basis V.unop)
  have hB (V : (Over U)ᵒᵖ) (k : Fin 1) :
      B V k = ModuleCat.exteriorPower.mk
        (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op V.unop.left))
        (b.basis V.unop) :=
    topExteriorPowerBasis_apply (b.basis V.unop) k
  have hmap {V W : Over U} (i : V ⟶ W) (k : Fin 1) :
      P'.map i.op (B (op W) k) = B (op V) k := by
    rw [hB, hB]
    change P.map i.left.op _ = _
    rw [exteriorPowerPresheaf_map_mk]
    congr 1
    funext a
    exact b.map_basis i a
  let e' := presheafIsoOfRankOneBasis P' B (fun i ↦ hmap i.unop 0)
  have hP : Presheaf.IsSheaf (J.over U) ((Over.forget U).op ⋙ P.presheaf) :=
    (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso e')).mp
      (SheafOfModules.unit R).isSheaf
  let t : P ⟶ (exteriorPower M n).val := PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
    (𝟙 ((sheafifyModules X).obj P))
  let a (V : Over U) :=
    LinearEquiv.ofBijective (t.app (op V.left)).hom (sheafificationUnit_bijective_on_open P U hP V)
  let c : LocalFrame (exteriorPower M n) U 1 :=
    { basis V := (B (op V)).map (a V)
      map_basis {V W} i k := by
        have hh : P.map i.left.op (B (op W) k) = B (op V) k := hmap i k
        exact (PresheafOfModules.naturality_apply t i.left.op (B (op W) k)).symm.trans
          (congrArg (fun x ↦ t.app (op V.left) x) hh) }
  refine ⟨c, fun V ↦ ?_⟩
  change t.app (op V.left) (B (op V) 0) = _
  rw [hB]
  rfl

/-- The top exterior power of a locally free sheaf of constant finite rank
is locally free of rank one. -/
theorem exteriorPower_isLocallyFreeOfRank_one {M : X.Modules} {n : ℕ}
    (h : IsLocallyFreeOfRank M n) : IsLocallyFreeOfRank (exteriorPower M n) 1 := by
  intro x
  obtain ⟨U, hx, ⟨b⟩⟩ := h x
  obtain ⟨c, _⟩ := exteriorPower_hasDeterminantFrame M U n b
  exact ⟨U, hx, ⟨c⟩⟩

end SchemeFoundations
