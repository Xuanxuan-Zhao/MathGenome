import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFieldProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFieldLinear
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaOpenTransport
import Mathlib.Algebra.Module.Submodule.Union
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Tower
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.AmitsurAlgebras
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DES01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaQCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveMorphismCalculus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import Mathlib.Algebra.Category.Ring.Adjunctions

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Cech GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Etale.QC
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaQCoh

lemma finiteProper {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (n : ℕ) : Module.Finite k (coh p n) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact (ProperCoh.affineFiniteness p _ (SchemeFoundations.CoherentModules.coherent_structure_sheaf X) n).1

theorem finite : Specs.GeoVolumeTwo.EtaQCoh.finite.{u} := by
  intro k _ _ X p hp n
  have : IsProper p := SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp.2
  exact finiteProper p n

section
variable {X : Scheme.{u}} {U : X.Etale}
lemma affineProduct [IsAffine U.left] (n : ℕ) (v : Fin n → Over U)
    (hv : ∀ i, IsAffine (v i).left.left) :
    IsAffine (∏ᶜ v : Over U).left.left := by
  let G := Scheme.Etale.forget X ⋙ Over.forget X
  induction n with
  | zero =>
    let t := isLimitEquivIsTerminalOfIsEmpty (Over U) _ (limit.isLimit (Discrete.functor v))
    let e := (Over.forget U ⋙ G).mapIso (t.uniqueUpToIso Over.mkIdTerminal)
    exact (IsAffine.iff_of_isIso e.hom).mpr (inferInstanceAs (IsAffine U.left))
  | succ n ih =>
    let w := fun i : Fin n => v i.succ
    let Y := (∏ᶜ w : Over U)
    have : IsAffine Y.left.left := ih w (fun i => hv i.succ)
    have : IsAffine (v 0).left.left := hv 0
    let e := (limit.isLimit (Discrete.functor v)).conePointUniqueUpToIso
      (extendFanIsLimit v (limit.isLimit (Discrete.functor w)) (prodIsProd (v 0) Y))
    let a : (pullback (v 0).hom Y.hom).left ≅ pullback (v 0).hom.left Y.hom.left :=
      (((IsPullback.of_hasPullback (v 0).hom Y.hom).map (Scheme.Etale.forget X)).map
        (Over.forget X)).isoPullback
    exact IsAffine.of_isIso ((G.mapIso ((Over.forget U).mapIso e ≪≫
      Over.prodLeftIsoPullback (v 0) Y)) ≪≫ a).hom

theorem affineBasis : Specs.GeoVolumeTwo.EtaQCoh.affineBasis.{u} := by
  intro X U hU S hS
  have : IsAffine U.left := hU
  obtain ⟨I,W,f,rfl⟩ := S.exists_eq_ofArrows
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff] at hS
  let C := fun i => (W i).left.affineCover
  let A := Σ i, (C i).I₀
  let V := fun a : A => Scheme.Etale.mk ((C a.1).f a.2 ≫ (W a.1).hom)
  let t : ∀ a : A, V a ⟶ W a.1 := fun a =>
    MorphismProperty.Over.homMk ((C a.1).f a.2) rfl trivial
  let g := fun a : A => t a ≫ f a.1
  have hc : (Set.univ : Set U.left) ⊆ ⋃ a : A, Set.range (g a).left := by
    intro x hx
    obtain ⟨i,y,rfl⟩ := Set.mem_iUnion.mp (hS.ge hx)
    obtain ⟨j,z,rfl⟩ := (C i).exists_eq y
    exact Set.mem_iUnion.mpr ⟨⟨i,j⟩,z,rfl⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun a => (g a).left.isOpenMap.isOpen_range) hc
  let e := (Fintype.equivFin s).symm
  let V' := fun i : ULift.{u} (Fin (Fintype.card s)) => Over.mk (g (e i.down))
  have hv : ∀ i, IsAffine (V' i).left.left := by
    intro i
    let a := (e i.down).val
    exact inferInstanceAs (IsAffine ((C a.1).X a.2))
  refine ⟨_,V',?_,fun _ => inferInstance,?_,hv,fun n a =>
    affineProduct _ (V' ∘ a) (fun i => hv (a i))⟩
  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    apply Set.mem_iUnion.mpr
    refine ⟨⟨j⟩,?_⟩
    change x ∈ Set.range (g (e j)).left
    rwa [hj]
  · intro i
    exact (Sieve.mem_ofArrows_iff ..).mpr ⟨_, t (e i.down), rfl⟩
end
section
variable (X : Scheme.{u})
abbrev R := CommRingCat.free.obj (PUnit.{u+1})
abbrev line := (Over.star X).obj (Spec R.{u})
abbrev points := (Scheme.Etale.forget X).op ⋙ yoneda.obj (line X)

def coord (U : X.Etale) : (points X).obj (op U) ≃ Γ(U.left, ⊤) :=
  ((Over.forgetAdjStar X).homEquiv ((Scheme.Etale.forget X).obj U) (Spec R)).symm.trans
    (((ΓSpec.adjunction.homEquiv U.left (op R)).symm.trans (CategoryTheory.opEquiv _ _)).trans
      (((CommRingCat.adj.homEquiv PUnit Γ(U.left, ⊤)).trans TypeCat.homEquiv).trans
        (Equiv.funUnique _ _)))

def coordinateIso : points X ≅ O X ⋙ forget AddCommGrpCat := by
  refine NatIso.ofComponents (fun U => (coord X U.unop).toIso) ?_
  intro U V f
  ext z
  let a := Over.forgetAdjStar X
  let b := ΓSpec.adjunction
  let g := (a.homEquiv ((Scheme.Etale.forget X).obj U.unop) (Spec R)).symm z
  let h := (b.homEquiv U.unop.left (op R)).symm g
  let E := fun T : X.Etale => ((CommRingCat.adj.homEquiv PUnit Γ(T.left, ⊤)).trans
    TypeCat.homEquiv).trans (Equiv.funUnique _ _)
  change E V.unop ((b.homEquiv V.unop.left (op R)).symm
    ((a.homEquiv _ (Spec R)).symm ((Scheme.Etale.forget X).map f.unop ≫ z))).unop =
    f.unop.left.appTop (E U.unop h.unop)
  rw [a.homEquiv_naturality_left_symm]
  change E V.unop ((b.homEquiv V.unop.left (op R)).symm (f.unop.left ≫ g)).unop = _
  rw [b.homEquiv_naturality_left_symm]
  change E V.unop (h.unop ≫ f.unop.left.appTop) = _
  exact congrArg (fun w : PUnit.{u+1} ⟶ (forget CommRingCat).obj Γ(V.unop.left, ⊤) =>
    w PUnit.unit) (CommRingCat.adj.homEquiv_naturality_right h.unop f.unop.left.appTop)

theorem structureSheaf : Specs.GeoVolumeTwo.EtaQCoh.structureSheaf.{u} := by
  intro Y
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat)
  exact (Presheaf.isSheaf_of_iso_iff (coordinateIso Y)).mp (EtaBasis.points Y _)
end
section
open AlgebraicTopology AmitsurComplexSpec
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  (M : ModuleCat.{u} A)

abbrev amitsurDiagram : CosimplicialObject AddCommGrpCat.{u} :=
  AmitsurAlgebrasSpec.diagram A B ⋙ tensorCoefficients A M ⋙ forget₂ _ AddCommGrpCat

lemma amitsur_d (p : ℕ) :
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat).map
      ((complex A B M).d (p : ℤ) ((p : ℤ)+1)) =
    (AlternatingCofaceMapComplex.obj (amitsurDiagram A B M)).d p (p+1) := by
  simp only [complex, CochainComplex.of_d, AlternatingCofaceMapComplex.obj]
  change (forget₂ (ModuleCat.{u} A) AddCommGrpCat).map (differential A B M p) = _
  rw [differential, Functor.map_sum, AlternatingCofaceMapComplex.objD]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Functor.map_zsmul]
  rfl

lemma amitsur_exact [Module.FaithfullyFlat A B] (p : ℕ) :
    (AlternatingCofaceMapComplex.obj (amitsurDiagram A B M)).ExactAt (p+1) := by
  have h := DES01.exactness.{u,u,u}.1 A B M ((p : ℤ)+1)
  rw [HomologicalComplex.exactAt_iff' _ (p : ℤ) _ ((p : ℤ)+1+1)
    (ComplexShape.prev_eq' _ (ComplexShape.up_mk _ _ rfl))
    (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))] at h
  rw [HomologicalComplex.exactAt_iff' _ p _ (p+1+1)
    (ComplexShape.prev_eq' _ (ComplexShape.up_mk _ _ rfl))
    (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))]
  refine ShortComplex.exact_of_iso ?_ (h.map (forget₂ _ AddCommGrpCat))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (amitsur_d A B M p).symm
  · exact (amitsur_d A B M (p+1)).symm
end

section
variable {X : Scheme.{u}} (F : AbSheaf X)

/-- Geometric input needed for the finite affine Čech criterion. -/
def HasAmitsurRows : Prop :=
  ∀ {U : X.Etale}, IsAffine U.left → ∀ {ι : Type u} (V : ι → Over U), Covers V →
    Finite ι → (∀ i, IsAffine (V i).left.left) →
    ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B)
      (_ : Module.FaithfullyFlat A B) (M : ModuleCat.{u} A),
      Nonempty (amitsurDiagram A B M ≅ EtaCech.cosimp V F)

lemma affineClasses (h : HasAmitsurRows F) (U : X.Etale) (ha : IsAffine U.left)
    (q : ℕ) (hq : 0 < q) :
    IsZero (((classes AddCommGrpCat.{u} X q).obj F).obj (op U)) := by
  refine EtaCech.acyclicAb X F _ true (affineBasis X) ?_ U ha q hq
  intro W hw ι V hc hf hv _ n hn
  obtain ⟨A,B,_,_,_,_,M,⟨e⟩⟩ := h hw V hc (hf rfl) hv
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (amitsur_exact A B M p).of_iso ((AlgebraicTopology.alternatingCofaceMapComplex _).mapIso e)

lemma twoOpenClasses (h : HasAmitsurRows F) {U Y Z : X.Etale} (f : Y ⟶ U) (g : Z ⟶ U)
    [Mono f] [Mono g] (cover : Set.range f.left ∪ Set.range g.left = Set.univ)
    (hy : IsAffine Y.left) (hz : IsAffine Z.left) (hw : IsAffine (pullback f g).left)
    (n : ℕ) (hn : 0 < n) :
    IsZero (((classes AddCommGrpCat.{u} X (n+1)).obj F).obj (op U)) := by
  obtain ⟨δ,_,_,_,hex⟩ := (EtaCech.mayerVietorisAb X F f g cover).2 n
  apply hex.isZero_of_both_zeros
  · exact (affineClasses F h _ hw n hn).eq_of_src _ _
  · apply biprod.hom_ext
    · exact (affineClasses F h _ hy _ (Nat.succ_pos n)).eq_of_tgt _ _
    · exact (affineClasses F h _ hz _ (Nat.succ_pos n)).eq_of_tgt _ _
end

section
variable {X : Scheme.{u}} (F : AbSheaf X)

/-- Evaluation at the final object and derived global sections use the same
complex after choosing an injective resolution. -/
def globalIso (q : ℕ) :
    (Derived.H AddCommGrpCat.{u} X q).obj F ≅
      ((classes AddCommGrpCat.{u} X q).obj F).obj (op (identityObject X)) :=
  let I := InjectiveResolution.of F
  EtaCech.resolutionIso (Derived.sections _ X) I q ≪≫
    (EtaCech.atIso I (identityObject X) q).symm

def classicalIso (q : ℕ) :
    (et X q).obj F ≅ (Derived.H AddCommGrpCat.{u} X q).obj F :=
  let I := InjectiveResolution.of F
  I.isoRightDerivedObj (Derived.sections _ X) q ≪≫
    (EtaCech.resolutionIso (Derived.sections _ X) I q).symm

lemma affineVanishing [IsAffine X] (h : HasAmitsurRows F) (q : ℕ) (hq : 0 < q) :
    IsZero ((Derived.H AddCommGrpCat.{u} X q).obj F) :=
  IsZero.of_iso (affineClasses F h (identityObject X) (inferInstanceAs (IsAffine X)) q hq)
    (globalIso F q)

lemma twoOpenVanishing (h : HasAmitsurRows F) {Y Z : X.Etale}
    (f : Y ⟶ identityObject X) (g : Z ⟶ identityObject X)
    [Mono f] [Mono g] (cover : Set.range f.left ∪ Set.range g.left = Set.univ)
    (hy : IsAffine Y.left) (hz : IsAffine Z.left) (hw : IsAffine (pullback f g).left)
    (n : ℕ) (hn : 0 < n) :
    IsZero ((et X (n+1)).obj F) :=
  IsZero.of_iso (twoOpenClasses F h f g cover hy hz hw n hn)
    (classicalIso F _ ≪≫ globalIso F _)
end
section
open SchemeFoundations.LineBundleSpecs (unit)
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange (multiply)
variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  (n : ℕ)

def etScalar (h : ok X) (a : k) : sheaf X h ⟶ sheaf X h where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft
      (show Γ(U.unop.left, ⊤) from ((Scheme.ΓSpecIso _).inv ≫ (U.unop.hom ≫ p).appTop) a))
    naturality := by
      intro U V f
      ext x
      let b : k →+* Γ(U.unop.left, ⊤) := ((Scheme.ΓSpecIso _).inv ≫ (U.unop.hom ≫ p).appTop).hom
      let c : k →+* Γ(V.unop.left, ⊤) := ((Scheme.ΓSpecIso _).inv ≫ (V.unop.hom ≫ p).appTop).hom
      let y : Γ(U.unop.left, ⊤) := x
      change c a * f.unop.left.appTop.hom y = f.unop.left.appTop.hom (b a * y)
      rw [map_mul]
      congr 1
      exact ConcreteCategory.congr_hom (show
        (Scheme.ΓSpecIso _).inv ≫ (V.unop.hom ≫ p).appTop =
        ((Scheme.ΓSpecIso _).inv ≫ (U.unop.hom ≫ p).appTop) ≫ f.unop.left.appTop by
          rw [Category.assoc, ← Scheme.Hom.comp_appTop, ← Category.assoc, show f.unop.left ≫ U.unop.hom = V.unop.hom from f.unop.w]) a
  }

abbrev zarScalar (a : k) : Z X ⟶ Z X :=
  (SheafOfModules.toSheaf X.ringCatSheaf).map (multiply (Over.mk p) a (unit X))

def zIso : (zar X n).obj (Z X) ≅ underlying p n :=
  (ZCoh.boundaries.2 (⊤ : X.Opens) n).some.symm.app (unit X)

lemma zIso_scalar (a : k) (x : (zar X n).obj (Z X)) :
    (zIso p n).hom ((zar X n).map (zarScalar p a) x) =
      a • (show coh p n from (zIso p n).hom x) := by
  let T := (ZCoh.boundaries.2 (⊤ : X.Opens) n).some
  have w := T.inv.naturality (multiply (Over.mk p) a (unit X))
  let H := baseCohomology p ⊤ n
  let D := forget₂ (ModuleCat.{u} k) AddCommGrpCat
  change (zar X n).map (zarScalar p a) ≫ (zIso p n).hom =
    (zIso p n).hom ≫ D.map (H.map (multiply (Over.mk p) a (unit X))) at w
  unfold H at w
  rw [ZCoh.scalarAction p ⊤ (unit X) a n] at w
  exact ConcreteCategory.congr_hom w x
end

section
variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  {l : ℕ} (hl : Nat.Prime l) [CharP k l]

/-- Works even on the empty open, whose ring of sections is trivial. -/
def powerHom {R : Type u} [CommRing R] (φ : k →+* R) : R →+ R where
  toFun x := x ^ l
  map_zero' := zero_pow hl.ne_zero
  map_add' x y := by
    have hz : (l : R) = 0 := by
      rw [← map_natCast φ, CharP.cast_eq_zero k l, map_zero]
    rw [add_pow_prime_eq' hl, hz, zero_mul, add_zero]

def etFrob (h : ok X) : sheaf X h ⟶ sheaf X h where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (powerHom (k := k) (R := Γ(U.unop.left, ⊤)) hl
      ((Scheme.ΓSpecIso _).inv ≫ (U.unop.hom ≫ p).appTop).hom)
    naturality := by
      intro U V f
      ext x
      exact (map_pow f.unop.left.appTop.hom (show Γ(U.unop.left, ⊤) from x) l).symm
  }

def zarFrob : Z X ⟶ Z X where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (powerHom (k := k) (R := Γ(X, U.unop)) hl
      ((Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ U.unop le_top).hom)
    naturality := by
      intro U V f
      ext x
      exact (map_pow (X.presheaf.map f).hom (show Γ(X, U.unop) from x) l).symm
  }

variable {p} {n : ℕ} (M : Model p n)

lemma frobenius_of_naturality
    (comm : (et X n).map (etFrob p hl M.h) ≫ M.e.hom =
      M.e.hom ≫ (zar X n).map (zarFrob p hl)) :
    Frob M l (etFrob p hl M.h) := by
  refine ⟨fun _ _ => rfl, ⟨zarFrob p hl, fun _ _ => rfl, comm⟩, ?_⟩
  let e := M.e ≪≫ M.z
  let t := etFrob p hl M.h
  intro d a x
  obtain ⟨s,hs,ha⟩ := M.scalar a
  obtain ⟨r,hr,hb⟩ := M.scalar (a ^ l)
  have eq : s ≫ t = t ≫ r := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    ext y
    change (show Γ(U.unop.left, ⊤) from s.hom.app (op U.unop) y) ^ l =
      r.hom.app (op U.unop) ((show Γ(U.unop.left, ⊤) from y) ^ l)
    rw [hs, hr, mul_pow, map_pow]
  have eq' := (et X n).congr_map eq
  rw [Functor.map_comp, Functor.map_comp] at eq'
  obtain ⟨y,rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective x
  change e.hom ((et X n).map t (e.inv (a • (show coh p n from e.hom y)))) =
    a ^ l • (show coh p n from e.hom ((et X n).map t (e.inv (e.hom y))))
  have he (v : (et X n).obj (sheaf X M.h)) : e.inv (e.hom v) = v :=
    ConcreteCategory.congr_hom e.hom_inv_id v
  change ∀ v, e.hom ((et X n).map s v) = a • (show coh p n from e.hom v) at ha
  rw [← ha, he, he, ← ConcreteCategory.comp_apply ((et X n).map s) ((et X n).map t), eq']
  exact hb _
end
section
variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
  (n : ℕ) (h : ok X)

/-- Transport of the scalar action through a comparison respecting
multiplication by regular functions from the base. -/
def modelOfComparison (e : (et X n).obj (sheaf X h) ≅ (zar X n).obj (Z X))
    (can : compares X h n e.hom)
    (nat : ∀ a : k, (et X n).map (etScalar p h a) ≫ e.hom =
      e.hom ≫ (zar X n).map (zarScalar p a))
    (fin : Module.Finite k (coh p n))
    (van : 1 < n → IsZero ((et X n).obj (sheaf X h))) : Model p n where
  h := h
  e := e
  canonical := can
  z := zIso p n
  finite := fin
  vanishes hn := AddCommGrpCat.isZero_iff_subsingleton.mp
    (IsZero.of_iso (van hn) (e ≪≫ zIso p n).symm)
  scalar a := by
    refine ⟨etScalar p h a, fun _ _ => rfl, fun x => ?_⟩
    have he := ConcreteCategory.congr_hom (nat a) x
    simp only [ConcreteCategory.comp_apply] at he ⊢
    rw [he]
    exact zIso_scalar p n a _
end
section
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
abbrev totalSpace := ∐ (fun i => (V i).left.left)
abbrev coverMap : totalSpace V ⟶ U.left := Sigma.desc (fun i => (V i).hom.left)
abbrev coverAlgebra : Algebra Γ(U.left, ⊤) Γ(totalSpace V, ⊤) :=
  (coverMap V).appTop.hom.toAlgebra

lemma coverFlat [Finite ι] [IsAffine U.left] (hc : Covers V)
    (hv : ∀ i, IsAffine (V i).left.left) :
    letI := coverAlgebra V
    Module.FaithfullyFlat Γ(U.left, ⊤) Γ(totalSpace V, ⊤) := by
  have hs : Surjective (coverMap V) :=
    Surjective.sigmaDesc_of_union_range_eq_univ
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp hc)
  have hf : Flat (coverMap V) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Flat) (fun i => by infer_instance)
  have : IsAffine (totalSpace V) := by unfold totalSpace; infer_instance
  exact (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (coverMap V)).mp ⟨hf,hs⟩
end

/-- The ring extension for the comparison is induced by the finite disjoint
union of all members of the family. -/
lemma rowsOfCoverComparison {X : Scheme.{u}} (F : AbSheaf X)
    (cmp : ∀ {U : X.Etale}, IsAffine U.left → ∀ {ι : Type u} (V : ι → Over U),
      Covers V → Finite ι → (∀ i, IsAffine (V i).left.left) →
      letI := coverAlgebra V
      ∃ M : ModuleCat.{u} Γ(U.left, ⊤),
        Nonempty (amitsurDiagram Γ(U.left, ⊤) Γ(totalSpace V, ⊤) M ≅ EtaCech.cosimp V F)) :
    HasAmitsurRows F := by
  intro U hu ι V hc hf hv
  let _ := coverAlgebra V
  obtain ⟨M,he⟩ := cmp hu V hc hf hv
  exact ⟨_,_,_,_,coverAlgebra V,coverFlat V hc hv,M,he⟩

section
open DerivedFormalization.Descent.AmitsurAlgebras
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)

abbrev projectionToSum {n : ℕ} (a : Fin (n+1) → ι) (i : Fin (n+1)) :
    (intersection V n a).left ⟶ totalSpace V :=
  (Pi.π (V ∘ a) i).left.left ≫ Sigma.ι (fun j => (V j).left.left) (a i)

lemma projectionToSum_base {n : ℕ} (a : Fin (n+1) → ι) (i : Fin (n+1)) :
    projectionToSum V a i ≫ coverMap V = (∏ᶜ (V ∘ a) : Over U).hom.left := by
  rw [projectionToSum, coverMap, Category.assoc, Sigma.ι_comp_desc]
  exact congrArg (fun f => f.left) (Over.w (Pi.π (V ∘ a) i))

lemma projectionToSum_face {n m : SimplexCategory} (f : m ⟶ n)
    (a : Fin (n.len+1) → ι) (i : Fin (m.len+1)) :
    (EtaCech.face V f.op a).left.left ≫ projectionToSum V (a ∘ f.toOrderHom) i =
      projectionToSum V a (f.toOrderHom i) := by
  rw [projectionToSum, ← Category.assoc]
  have w : (EtaCech.face V f.op a) ≫ Pi.π (V ∘ (a ∘ f.toOrderHom)) i =
    Pi.π (V ∘ a) (f.toOrderHom i) := Pi.lift_comp_π _ _
  exact congrArg (fun z => z.left.left ≫ Sigma.ι (fun j => (V j).left.left)
    (a (f.toOrderHom i))) w

abbrev intersectionAlgebra {n : ℕ} (a : Fin (n+1) → ι) :
    Algebra Γ(U.left, ⊤) Γ((intersection V n a).left, ⊤) :=
  (∏ᶜ (V ∘ a) : Over U).hom.left.appTop.hom.toAlgebra

attribute [local instance] coverAlgebra intersectionAlgebra

def factorMap {n : ℕ} (a : Fin (n+1) → ι) (i : Fin (n+1)) :
    Γ(totalSpace V, ⊤) →ₐ[Γ(U.left, ⊤)] Γ((intersection V n a).left, ⊤) where
  toRingHom := (projectionToSum V a i).appTop.hom
  commutes' x := ConcreteCategory.congr_hom
    ((Scheme.Hom.comp_appTop (projectionToSum V a i) (coverMap V)).symm.trans
      (congrArg Scheme.Hom.appTop (projectionToSum_base V a i))) x

def component {n : ℕ} (a : Fin (n+1) → ι) :=
  liftFactors (factorMap V a)

lemma component_face {n m : SimplexCategory} (f : m ⟶ n) (a : Fin (n.len+1) → ι)
    (x : TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (m.len+1)) :
    component V a (DerivedFormalization.Descent.AmitsurAlgebras.map f.toOrderHom x) =
      (EtaCech.face V f.op a).left.left.appTop (component V (a ∘ f.toOrderHom) x) := by
  let b := a ∘ f.toOrderHom
  let g := EtaCech.face V f.op a
  have eq : g.left.left ≫ (∏ᶜ (V ∘ b) : Over U).hom.left =
      (∏ᶜ (V ∘ a) : Over U).hom.left :=
    congrArg (fun z => z.left) (Over.w g)
  let φ : Γ((intersection V m.len b).left, ⊤) →ₐ[Γ(U.left, ⊤)]
      Γ((intersection V n.len a).left, ⊤) := {
    toRingHom := g.left.left.appTop.hom
    commutes' := fun y => ConcreteCategory.congr_hom
      ((Scheme.Hom.comp_appTop g.left.left (∏ᶜ (V ∘ b) : Over U).hom.left).symm.trans
        (congrArg Scheme.Hom.appTop eq)) y }
  suffices w : (component V a).comp
      (DerivedFormalization.Descent.AmitsurAlgebras.map f.toOrderHom) =
      φ.comp (component V b) from DFunLike.congr_fun w x
  apply DerivedFormalization.Descent.AmitsurAlgebras.hom_ext
  intro i
  rw [AlgHom.comp_assoc, map_comp_factor, AlgHom.comp_assoc, component, component,
    liftFactors_comp_factor, liftFactors_comp_factor]
  apply AlgHom.ext
  intro y
  exact ConcreteCategory.congr_hom ((congrArg Scheme.Hom.appTop
    (projectionToSum_face V f a i).symm).trans
      (Scheme.Hom.comp_appTop g.left.left (projectionToSum V b i))) y
end

section
open DerivedFormalization.Descent.AmitsurAlgebras
open scoped TensorProduct Simplicial
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)
attribute [local instance] coverAlgebra intersectionAlgebra


abbrev coeff := ModuleCat.of Γ(U.left, ⊤) Γ(U.left, ⊤)
abbrev tensorTerm (n : ℕ) := TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n+1) ⊗[Γ(U.left, ⊤)] Γ(U.left, ⊤)

def evalO (h : ok X) {n : ℕ} (a : Fin (n+1) → ι) :
    (amitsurDiagram Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (coeff (U := U))).obj ⦋n⦌ ⟶
      (sheaf X h).obj.obj (op (intersection V n a)) :=
  AddCommGrpCat.ofHom ((component V a).toLinearMap.comp
    (TensorProduct.rid Γ(U.left, ⊤) (TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n+1))).toLinearMap).toAddMonoidHom

lemma evalO_naturality (h : ok X) {m n : SimplexCategory} (f : m ⟶ n)
    (a : Fin (n.len+1) → ι) :
    (amitsurDiagram Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (coeff (U := U))).map f ≫ evalO V h a =
      evalO V h (a ∘ f.toOrderHom) ≫
        (sheaf X h).obj.map (EtaCech.face V f.op a).left.op := by
  ext z
  let g : TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (m.len+1) →ₐ[Γ(U.left, ⊤)] TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n.len+1) :=
    DerivedFormalization.Descent.AmitsurAlgebras.map f.toOrderHom
  let y : tensorTerm V m.len := z
  change component V a (TensorProduct.rid Γ(U.left, ⊤) _
    (TensorProduct.map g.toLinearMap (LinearMap.id (R := Γ(U.left, ⊤)) (M := Γ(U.left, ⊤))) y)) =
    (EtaCech.face V f.op a).left.left.appTop
      (component V (a ∘ f.toOrderHom) (TensorProduct.rid Γ(U.left, ⊤) _ y))
  have w : TensorProduct.rid Γ(U.left, ⊤) _ (TensorProduct.map g.toLinearMap
      (LinearMap.id (R := Γ(U.left, ⊤)) (M := Γ(U.left, ⊤))) y) = g (TensorProduct.rid Γ(U.left, ⊤) _ y) := by
    induction y using TensorProduct.inductionOn with
    | tmul x r => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [w]
  exact component_face V f a _

def structureRow (h : ok X) :
    amitsurDiagram Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (coeff (U := U)) ⟶ EtaCech.cosimp V (sheaf X h) where
  app n := Pi.lift (fun a : Fin (n.len+1) → ι => evalO V h a)
  naturality {m n} f := by
    apply Pi.hom_ext
    intro a
    rw [Category.assoc, Pi.lift_comp_π, Category.assoc]
    dsimp [EtaCech.cosimp, FormalCoproduct.cosimplicialObjectFunctor]
    erw [Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    exact evalO_naturality V h f a

/-- This is the remaining ring comparison, expressed on elements. -/
def tensorComparison (n : ℕ) :
    TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n+1) →
      ∀ a : Fin (n+1) → ι, Γ((intersection V n a).left, ⊤) :=
  fun x a => component V a x

lemma structureRowIso (h : ok X) (n : SimplexCategory)
    (hb : Function.Bijective (tensorComparison V n.len)) :
    IsIso ((structureRow V h).app n) := by
  let D := EtaCech.values V (sheaf X h) n.len
  let t := TensorProduct.rid Γ(U.left, ⊤)
    (TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n.len+1))
  let g := (structureRow V h).app n
  have hw (x : tensorTerm V n.len) (a : Fin (n.len+1) → ι) :
      Pi.π D a (g x) = tensorComparison V n.len (t x) a := by
    exact ConcreteCategory.congr_hom (Pi.lift_comp_π (f := D) (fun b => evalO V h b) a) x
  apply (ConcreteCategory.isIso_iff_bijective g).mpr
  constructor
  · intro x y e
    apply t.injective
    apply hb.injective
    funext a
    exact (hw x a).symm.trans ((congrArg (fun z => Pi.π D a z) e).trans (hw y a))
  · intro y
    obtain ⟨x,hx⟩ := hb.surjective (fun a => Pi.π D a y)
    obtain ⟨z,rfl⟩ := t.surjective x
    refine ⟨z,?_⟩
    apply Concrete.limit_ext (Discrete.functor D)
    rintro ⟨a⟩
    exact (hw z a).trans (congrFun hx a)
end

lemma structureRows {X : Scheme.{u}} (h : ok X)
    (hb : ∀ {U : X.Etale}, IsAffine U.left → ∀ {ι : Type u} (V : ι → Over U),
      Covers V → Finite ι → (∀ i, IsAffine (V i).left.left) →
      ∀ n, Function.Bijective (tensorComparison V n)) :
    HasAmitsurRows (sheaf X h) := by
  apply rowsOfCoverComparison
  intro U hu ι V hc hf hv
  have : ∀ n, IsIso ((structureRow V h).app n) :=
    fun n => structureRowIso V h n (hb hu V hc hf hv n.len)
  have : IsIso (structureRow V h) := NatIso.isIso_of_isIso_app _
  exact ⟨coeff (U := U), ⟨asIso (structureRow V h)⟩⟩

section
open scoped TensorProduct
open PiTensorProduct
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {ι : Type u} {D : ι → Type u} [∀ i, AddCommGroup (D i)] [∀ i, Module A (D i)]
  {J : Type} [Fintype J]

/-- Tensor powers of a finite direct product distribute over tuples of summands. -/
lemma tensorDistribute [Finite ι] (e : B ≃ₗ[A] ∀ i, D i) :
    Function.Bijective (fun x : (⨂[A] _ : J, B) => fun a : J → ι =>
      PiTensorProduct.map (fun j => (LinearMap.proj (a j)).comp e.toLinearMap) x) := by
  classical
  let _ := Fintype.ofFinite ι
  let p (i : ι) := (LinearMap.proj i).comp e.toLinearMap
  let s (i : ι) := e.symm.toLinearMap.comp (LinearMap.single A D i)
  let P (a : J → ι) := PiTensorProduct.map (fun j => p (a j))
  let S (a : J → ι) := PiTensorProduct.map (fun j => s (a j))
  let L : (∀ a : J → ι, ⨂[A] j, D (a j)) →ₗ[A] (⨂[A] _ : J, B) :=
    ∑ a, (S a).comp (LinearMap.proj a)
  let R := LinearMap.pi P
  have left : L.comp R = LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change (∑ a, (S a).comp (LinearMap.proj a)) (R (PiTensorProduct.tprod A x)) = PiTensorProduct.tprod A x
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, R, LinearMap.pi_apply, S, P,
      map_tprod]
    have h (y : B) : (∑ i, s i (p i y)) = y := by
      apply e.injective
      rw [map_sum]
      simp [s,p]
      exact Finset.univ_sum_single (e y)
    exact ((PiTensorProduct.tprod A (s := fun _ : J => B)).map_sum
      (α := fun _ => ι) (fun j i => s i (p i (x j)))).symm.trans
        (congrArg (PiTensorProduct.tprod A) (funext fun j => h (x j)))
  have right : R.comp L = LinearMap.id := by
    apply LinearMap.ext
    intro y
    funext a
    change P a ((∑ b, (S b).comp (LinearMap.proj b)) y) = y a
    rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single a]
    · have hh : (P a).comp (S a) = LinearMap.id := by
        unfold P S
        rw [← PiTensorProduct.map_comp]
        convert PiTensorProduct.map_id (R := A) (s := fun j => D (a j)) using 2
        funext j
        ext z
        simp [s,p]
      exact DFunLike.congr_fun hh (y a)
    · intro b _ hba
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hba
      have hh : (P a).comp (S b) = 0 := by
        apply PiTensorProduct.ext
        apply MultilinearMap.ext
        intro x
        change P a (S b (PiTensorProduct.tprod A x)) = 0
        unfold P S
        rw [map_tprod, map_tprod]
        apply MultilinearMap.map_coord_zero _ j
        simp [p,s, Pi.single_eq_of_ne hj.symm]
      exact DFunLike.congr_fun hh (y b)
    · simp
  exact ⟨Function.LeftInverse.injective (g := L) (f := R)
    (fun x => DFunLike.congr_fun left x),
    Function.RightInverse.surjective (g := L) (f := R) (fun y => DFunLike.congr_fun right y)⟩
end

section
open Over.ConstructProducts
open GeoVolumeTwo.Etale.Cech
variable {X : Scheme.{u}} {U : X.Etale} {J : Type} [Fintype J] (v : J → Over U)

abbrev tupleRing (i : J) := Γ((v i).left.left, ⊤)
abbrev sectionsTuple := Γ((∏ᶜ v : Over U).left.left, ⊤)
abbrev pieceAlg (i : J) : Algebra Γ(U.left, ⊤) (tupleRing v i) :=
  (v i).hom.left.appTop.hom.toAlgebra
abbrev tupleAlg : Algebra Γ(U.left, ⊤) (sectionsTuple v) :=
  (∏ᶜ v : Over U).hom.left.appTop.hom.toAlgebra

attribute [local instance] pieceAlg tupleAlg

def pieceMap (i : J) : tupleRing v i →ₐ[Γ(U.left, ⊤)] sectionsTuple v where
  toRingHom := (Pi.π v i).left.left.appTop.hom
  commutes' x := ConcreteCategory.congr_hom
    ((Scheme.Hom.comp_appTop (Pi.π v i).left.left (v i).hom.left).symm.trans
      (congrArg Scheme.Hom.appTop (congrArg (fun f => f.left) (Over.w (Pi.π v i))))) x

abbrev tupleDiagram :=
  (widePullbackDiagramOfDiagramOver U (Discrete.functor v) ⋙ Scheme.Etale.forget X) ⋙
    Over.forget X

def tupleLimit [IsAffine U.left] (hv : ∀ i, IsAffine (v i).left.left) := by
  have : ∀ i, IsAffine ((tupleDiagram v).obj i) := by
    rintro (_|j)
    · exact inferInstanceAs (IsAffine U.left)
    · exact hv j
  exact isLimitOfPreserves (K := tupleDiagram v) Scheme.Γ.rightOp
    (isLimitOfPreserves (Over.forget X) (isLimitOfPreserves (Scheme.Etale.forget X)
      (IsLimit.ofRightAdjoint (conesEquiv U (Discrete.functor v)).toAdjunction (limit.isLimit _))))

variable [IsAffine U.left] (hv : ∀ i, IsAffine (v i).left.left)
include hv in
lemma tupleUniversal (S : Type u) [CommRing S] [Algebra Γ(U.left, ⊤) S]
    (f : ∀ i, tupleRing v i →ₐ[Γ(U.left, ⊤)] S) :
    ∃! g : sectionsTuple v →ₐ[Γ(U.left, ⊤)] S, ∀ i, g.comp (pieceMap v i) = f i := by
  let D := tupleDiagram v ⋙ Scheme.Γ.rightOp
  let c : Cone D := WidePullbackShape.mkCone (X := op (CommRingCat.of S)) (F := D)
    (CommRingCat.ofHom (algebraMap Γ(U.left, ⊤) S)).op
    (fun i => (CommRingCat.ofHom (f i).toRingHom).op)
    (by
      intro i
      apply Quiver.Hom.unop_inj
      ext x
      exact (f i).commutes x)
  let l := tupleLimit v hv
  let g : sectionsTuple v →ₐ[Γ(U.left, ⊤)] S := {
    toRingHom := (l.lift c).unop.hom
    commutes' := fun x => ConcreteCategory.congr_hom
      (congrArg Quiver.Hom.unop (l.fac c none)) x }
  refine ⟨g,fun i => ?_,fun h hh => ?_⟩
  · apply AlgHom.ext
    intro x
    exact ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop (l.fac c (some i))) x
  · have w : (CommRingCat.ofHom h.toRingHom).op = l.lift c := by
      refine l.uniq c (CommRingCat.ofHom h.toRingHom).op ?_
      rintro (_|i)
      · apply Quiver.Hom.unop_inj
        ext x
        exact h.commutes x
      · apply Quiver.Hom.unop_inj
        ext x
        exact DFunLike.congr_fun (hh i) x
    exact AlgHom.ext fun x => ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop w) x

open scoped TensorProduct

def tupleMap : (⨂[Γ(U.left, ⊤)] i, tupleRing v i) →ₐ[Γ(U.left, ⊤)] sectionsTuple v :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra Γ(U.left, ⊤) J (sectionsTuple v)).compLinearMap
      (fun i => (pieceMap v i).toLinearMap))
    (by simp) (by intro x y; simp [Finset.prod_mul_distrib])

omit [IsAffine U.left] in
lemma tupleMap_tprod (x : ∀ i, tupleRing v i) :
    tupleMap v (PiTensorProduct.tprod Γ(U.left, ⊤) x) = ∏ i, pieceMap v i (x i) := by
  change PiTensorProduct.lift _ (PiTensorProduct.tprod _ x) = _
  rw [PiTensorProduct.lift.tprod]
  rfl

omit [IsAffine U.left] in
lemma tupleMap_factor [DecidableEq J] (i : J) :
    (tupleMap v).comp (PiTensorProduct.singleAlgHom i) = pieceMap v i := by
  apply AlgHom.ext
  intro b
  let x : ∀ j, tupleRing v j := Pi.mulSingle i b
  change tupleMap v (PiTensorProduct.tprod _ x) = _
  rw [tupleMap_tprod, Finset.prod_eq_single i]
  · simp [x]
  · intro j _ hj
    simp [x, Pi.mulSingle_eq_of_ne hj]
  · simp

include hv in
lemma tupleMap_bijective : Function.Bijective (tupleMap v) := by
  classical
  let T := ⨂[Γ(U.left, ⊤)] i, tupleRing v i
  obtain ⟨g,hg,_⟩ := tupleUniversal v hv T (fun i => PiTensorProduct.singleAlgHom (R := Γ(U.left, ⊤)) (A := fun i => ↥(tupleRing v i)) i)
  have h₁ : g.comp (tupleMap v) = AlgHom.id _ _ := by
    apply PiTensorProduct.algHom_ext
    intro i
    rw [AlgHom.comp_assoc, tupleMap_factor, hg, AlgHom.id_comp]
  have h₂ : (tupleMap v).comp g = AlgHom.id _ _ := by
    apply (tupleUniversal v hv (sectionsTuple v) (pieceMap v)).unique
    · intro i
      rw [AlgHom.comp_assoc, hg, tupleMap_factor]
    · intro i; rw [AlgHom.id_comp]
  exact ⟨Function.LeftInverse.injective (g := g) (f := tupleMap v)
    (fun x => DFunLike.congr_fun h₁ x), Function.RightInverse.surjective (g := g)
      (f := tupleMap v) (fun x => DFunLike.congr_fun h₂ x)⟩
end

lemma sectionsSum {ι : Type u} (Y : ι → Scheme.{u}) :
    Function.Bijective (fun x : Γ(∐ Y, ⊤) => fun i => (Sigma.ι Y i).appTop x) := by
  let c := (Cofan.mk (∐ Y) (Sigma.ι Y)).op
  have l : IsLimit c := Cofan.IsColimit.op (coproductIsCoproduct Y)
  let r := (Fan.isLimitMapConeEquiv Scheme.Γ _ c) (isLimitOfPreserves _ l)
  let s := CommRingCat.piFanIsLimit (fun i => Γ(Y i, ⊤))
  let e := r.conePointUniqueUpToIso s
  have h : (fun x : Γ(∐ Y, ⊤) => fun i => (Sigma.ι Y i).appTop x) = e.hom := by
    funext x i
    exact (ConcreteCategory.congr_hom (r.conePointUniqueUpToIso_hom_comp s ⟨i⟩) x).symm
  rw [h]
  exact ConcreteCategory.bijective_of_isIso e.hom

section
open DerivedFormalization.Descent.AmitsurAlgebras
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u} (V : ι → Over U)

abbrev memberAlgebra (i : ι) : Algebra Γ(U.left, ⊤) Γ((V i).left.left, ⊤) :=
  (V i).hom.left.appTop.hom.toAlgebra
attribute [local instance] memberAlgebra coverAlgebra intersectionAlgebra tupleAlg pieceAlg

def evalMember (i : ι) :
    Γ(totalSpace V, ⊤) →ₐ[Γ(U.left, ⊤)] Γ((V i).left.left, ⊤) where
  toRingHom := (Sigma.ι (fun j => (V j).left.left) i).appTop.hom
  commutes' x := ConcreteCategory.congr_hom
    ((Scheme.Hom.comp_appTop (Sigma.ι (fun j => (V j).left.left) i) (coverMap V)).symm.trans
      (congrArg Scheme.Hom.appTop (Sigma.ι_comp_desc (fun j => (V j).hom.left) i))) x

def sectionsSumEquiv : Γ(totalSpace V, ⊤) ≃ₗ[Γ(U.left, ⊤)] ∀ i, Γ((V i).left.left, ⊤) :=
  LinearEquiv.ofBijective (LinearMap.pi fun i => (evalMember V i).toLinearMap)
    (sectionsSum (fun i => (V i).left.left))

lemma component_eq {n : ℕ} (a : Fin (n+1) → ι)
    (x : TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n+1)) :
    component V a x = tupleMap (V ∘ a)
      (PiTensorProduct.map (fun j => (evalMember V (a j)).toLinearMap) x) := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul_tprod r f =>
    rw [map_smul, map_smul, map_smul, PiTensorProduct.map_tprod]
    exact congrArg (fun z => r • z) ((liftFactors_tprod (factorMap V a) f).trans
      (tupleMap_tprod (V ∘ a) (fun i => evalMember V (a i) (f i))).symm)

lemma tensorComparison_bijective [Finite ι] [IsAffine U.left]
    (hv : ∀ i, IsAffine (V i).left.left) (n : ℕ) :
    Function.Bijective (tensorComparison V n) := by
  let e := Equiv.piCongrRight (fun a : Fin (n+1) → ι =>
    Equiv.ofBijective (tupleMap (V ∘ a)) (tupleMap_bijective (V ∘ a) (fun i => hv (a i))))
  have h := e.bijective.comp (tensorDistribute (J := Fin (n+1)) (sectionsSumEquiv V))
  convert h using 1
  funext x
  funext a
  exact component_eq V a x
end

section
open GeoVolumeTwo.Etale.QC
open DerivedFormalization.Descent.AmitsurAlgebras
open scoped TensorProduct
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u}
  (M : ModuleCat.{u} Γ(X, ⊤)) (V : ι → Over U)

abbrev raw := algebras X ⋙ AmitsurComplexSpec.tensorCoefficients _ M ⋙ forget₂ _ AddCommGrpCat

abbrev localAlg (U : X.Etale) : Algebra Γ(X, ⊤) Γ(U.left, ⊤) := algebraAt X (op U)
attribute [local instance] localAlg coverAlgebra intersectionAlgebra
abbrev localModule (U : X.Etale) := ModuleCat.of Γ(U.left, ⊤) (Γ(U.left, ⊤) ⊗[Γ(X, ⊤)] M)

lemma tower {Y : X.Etale} (t : Y ⟶ U) :
    letI := t.left.appTop.hom.toAlgebra
    IsScalarTower Γ(X, ⊤) Γ(U.left, ⊤) Γ(Y.left, ⊤) := by
  let _ := t.left.appTop.hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact ConcreteCategory.congr_hom ((congrArg Scheme.Hom.appTop
    (show t.left ≫ U.hom = Y.hom from t.w).symm).trans
      (Scheme.Hom.comp_appTop t.left U.hom)) x

abbrev tensorLocal (n : ℕ) := TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n+1) ⊗[Γ(U.left, ⊤)] localModule M U
abbrev tupleSections (n : ℕ) (a : Fin (n+1) → ι) := Γ((intersection V n a).left, ⊤)

def tensorIso [Finite ι] [IsAffine U.left] (hv : ∀ i, IsAffine (V i).left.left)
    (n : ℕ) : TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n+1) ≃ₗ[Γ(U.left, ⊤)]
      ∀ a, tupleSections V n a :=
  LinearEquiv.ofBijective (LinearMap.pi fun a : Fin (n+1) → ι => (component V a).toLinearMap)
    (tensorComparison_bijective V hv n)

def cancelIso {n : ℕ} (a : Fin (n+1) → ι) :
    (tupleSections V n a ⊗[Γ(U.left, ⊤)] localModule M U) ≃+ (raw M).obj (op (intersection V n a)) := by
  have : IsScalarTower Γ(X, ⊤) Γ(U.left, ⊤) (tupleSections V n a) :=
    tower (∏ᶜ (V ∘ a) : Over U).hom
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(X, ⊤) Γ(U.left, ⊤)
    Γ(U.left, ⊤) (tupleSections V n a) M).toAddEquiv

def moduleIso [Finite ι] [IsAffine U.left] (hv : ∀ i, IsAffine (V i).left.left)
    (n : ℕ) : tensorLocal M V n ≃+ ∀ a, (raw M).obj (op (intersection V n a)) := by
  classical
  let _ := Fintype.ofFinite ι
  exact ((TensorProduct.congr (tensorIso V hv n) (LinearEquiv.refl _ (localModule M U))).trans
    (TensorProduct.piLeft Γ(U.left, ⊤) (localModule M U) (fun a => ↥(tupleSections V n a)))).toAddEquiv.trans
      (AddEquiv.piCongrRight (cancelIso M V))

abbrev pureLocal (U : X.Etale) (m : M) : localModule M U :=
  (1 : Γ(U.left, ⊤)) ⊗ₜ[Γ(X, ⊤)] m

lemma moduleIso_pure [Finite ι] [IsAffine U.left] (hv : ∀ i, IsAffine (V i).left.left)
    (n : ℕ) (x : TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (n+1))
    (m : M) (a : Fin (n+1) → ι) :
    moduleIso M V hv n (x ⊗ₜ[Γ(U.left, ⊤)] pureLocal M U m) a =
      component V a x ⊗ₜ[Γ(X, ⊤)] m := by
  change ((1 : Γ(U.left, ⊤)) • component V a x) ⊗ₜ[Γ(X, ⊤)] m = _
  rw [one_smul]

lemma tensorLocal_induction (n : ℕ) (P : tensorLocal M V n → Prop)
    (hp : ∀ x m, P (x ⊗ₜ[Γ(U.left, ⊤)] pureLocal M U m))
    (ha : ∀ x y, P x → P y → P (x+y)) (x : tensorLocal M V n) : P x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact ha _ _ hx hy
  | tmul b y =>
    change Γ(U.left, ⊤) ⊗[Γ(X, ⊤)] M at y
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [TensorProduct.tmul_add]
      exact ha _ _ hy hz
    | tmul r m =>
      have e : r ⊗ₜ[Γ(X, ⊤)] m = r • (pureLocal M U m : Γ(U.left, ⊤) ⊗[Γ(X, ⊤)] M) := by
        rw [pureLocal, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change P (b ⊗ₜ[Γ(U.left, ⊤)] (r ⊗ₜ[Γ(X, ⊤)] m))
      rw [e, ← TensorProduct.smul_tmul]
      exact hp _ _
end

lemma structureAmitsur (X : Scheme.{u}) (h : ok X) : HasAmitsurRows (sheaf X h) :=
  structureRows h fun {_} _ {_} V _ _ hv => tensorComparison_bijective V hv

lemma affineStructureClasses {X : Scheme.{u}} (h : ok X) (U : X.Etale) [IsAffine U.left]
    (n : ℕ) (hn : 0 < n) :
    IsZero (((classes AddCommGrpCat.{u} X n).obj (sheaf X h)).obj (op U)) :=
  affineClasses _ (structureAmitsur X h) U inferInstance n hn

section
open AmitsurComplexSpec
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B] (N : ModuleCat.{u} A)

lemma aug_injective : Function.Injective (augmentation A B N) := by
  have h := DES01.exactness.{u,u,u}.1 A B N (-1)
  rw [HomologicalComplex.exactAt_iff' (complex A B N) (-2) (-1) 0
    (ComplexShape.prev_eq' _ (ComplexShape.up_mk _ _ rfl))
    (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))] at h
  have m := (ShortComplex.exact_iff_mono ((complex A B N).sc' (-2) (-1) 0) (by
    change (complex A B N).d (-2) (-2+1) = 0
    rfl)).mp h
  change Mono ((complex A B N).d (-1) (-1+1)) at m
  exact (ModuleCat.mono_iff_injective _).mp m

lemma aug_lift (x : degree A B N 0)
    (hx : coface A B N (p := 0) 0 x = coface A B N (p := 0) 1 x) :
    ∃ y, augmentation A B N y = x := by
  have h := DES01.exactness.{u,u,u}.1 A B N 0
  rw [HomologicalComplex.exactAt_iff' (complex A B N) (-1) 0 1
    (ComplexShape.prev_eq' _ (ComplexShape.up_mk _ _ rfl))
    (ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl))] at h
  have h' := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h
  change Function.Exact ((complex A B N).d (-1) (-1+1)) ((complex A B N).d 0 (0+1)) at h'
  change Function.Exact (augmentation A B N) (differential A B N 0) at h'
  apply (h' x).mp
  simp [differential, Fin.sum_univ_two, hx]
end
section
open DerivedFormalization.Descent.AmitsurAlgebras
open scoped TensorProduct Simplicial
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u}
  (M : ModuleCat.{u} Γ(X, ⊤)) (V : ι → Over U)
attribute [local instance] localAlg coverAlgebra intersectionAlgebra

abbrev η := toSheafify X.smallEtaleTopology (raw M)
abbrev aug := AmitsurComplexSpec.augmentation Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (localModule M U)
abbrev term := amitsurDiagram Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (localModule M U)
abbrev baseArrow {n : ℕ} (a : Fin (n+1) → ι) := (∏ᶜ (V ∘ a) : Over U).hom
variable [Finite ι] [IsAffine U.left] (hv : ∀ i, IsAffine (V i).left.left)

lemma moduleIso_aug (x : (raw M).obj (op U)) (a : Fin 1 → ι) :
    moduleIso M V hv 0 (aug M V x) a = (raw M).map (baseArrow V a).op x := by
  change Γ(U.left, ⊤) ⊗[Γ(X, ⊤)] M at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul r m =>
    have w : aug M V (r ⊗ₜ[Γ(X, ⊤)] m) =
        algebraMap Γ(U.left, ⊤) (TensorPower Γ(U.left, ⊤) Γ(totalSpace V, ⊤) 1) r ⊗ₜ[Γ(U.left, ⊤)]
        pureLocal M U m := by
      change DerivedFormalization.Descent.AmitsurComplex.augmentation Γ(U.left, ⊤) Γ(totalSpace V, ⊤) (localModule M U) (r ⊗ₜ[Γ(X, ⊤)] m) = _
      rw [DerivedFormalization.Descent.AmitsurComplex.augmentation_apply]
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, pureLocal]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [w, moduleIso_pure, AlgHom.commutes]
    rfl

lemma moduleIso_face {m n : SimplexCategory} (f : m ⟶ n)
    (x : tensorLocal M V m.len) (a : Fin (n.len+1) → ι) :
    moduleIso M V hv n.len ((term M V).map f x) a =
      (raw M).map (EtaCech.face V f.op a).left.op
        (moduleIso M V hv m.len x (a ∘ f.toOrderHom)) := by
  induction x using tensorLocal_induction M V m.len with
  | ha x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | hp x m' =>
    let g := DerivedFormalization.Descent.AmitsurAlgebras.map
      (A := ↥Γ(U.left, ⊤)) (B := ↥Γ(totalSpace V, ⊤)) f.toOrderHom
    have w : (term M V).map f (x ⊗ₜ[Γ(U.left, ⊤)] pureLocal M U m') =
        g x ⊗ₜ[Γ(U.left, ⊤)] pureLocal M U m' := by
      exact TensorProduct.map_tmul g.toLinearMap LinearMap.id _ _
    rw [w, moduleIso_pure, moduleIso_pure, component_face]
    rfl

lemma η_injective : Function.Injective ((η M).app (op U)) := by
  intro x y h
  obtain ⟨J,W,hc,hf,he,hw,_⟩ := affineBasis X U inferInstance _
    (Presheaf.equalizerSieve_mem X.smallEtaleTopology (η M) x y h)
  have : Finite J := hf rfl
  have : Module.FaithfullyFlat Γ(U.left, ⊤) Γ(totalSpace W, ⊤) := coverFlat W hc hw
  apply aug_injective Γ(U.left, ⊤) Γ(totalSpace W, ⊤) (localModule M U)
  apply (moduleIso M W hw 0).injective
  funext a
  change moduleIso M W hw 0 (aug M W x) a = moduleIso M W hw 0 (aug M W y) a
  rw [moduleIso_aug, moduleIso_aug]
  let π := Pi.π (W ∘ a) 0
  exact (show Presheaf.equalizerSieve x y (baseArrow W a) from by
    rw [show baseArrow W a = π.left ≫ (W (a 0)).hom from (Over.w π).symm]
    exact (Presheaf.equalizerSieve x y).downward_closed (he (a 0)) _)


lemma η_surjective : Function.Surjective ((η M).app (op U)) := by
  intro y
  let F := (associated X M).obj
  obtain ⟨J,W,hc,hf,he,hw,hi⟩ := affineBasis X U inferInstance _
    (Presheaf.imageSieve_mem X.smallEtaleTopology (η M) y)
  have : Finite J := hf rfl
  have : Module.FaithfullyFlat Γ(U.left, ⊤) Γ(totalSpace W, ⊤) := coverFlat W hc hw
  have localLift (a : Fin 1 → J) :
      ∃ x, (η M).app (op (intersection W 0 a)) x = F.map (baseArrow W a).op y := by
    change Presheaf.imageSieve (η M) y (baseArrow W a)
    let π := Pi.π (W ∘ a) 0
    rw [show baseArrow W a = π.left ≫ (W (a 0)).hom from (Over.w π).symm]
    exact (Presheaf.imageSieve (η M) y).downward_closed (he (a 0)) _
  choose z hz using localLift
  obtain ⟨x,hx⟩ := (moduleIso M W hw 0).surjective z
  have compat (i : Fin 2) (a : Fin 2 → J) :
      (η M).app (op (intersection W 1 a))
        (moduleIso M W hw 1 ((term M W).map (SimplexCategory.δ i) x) a) =
          F.map (baseArrow W a).op y := by
    rw [moduleIso_face, hx, NatTrans.naturality_apply]
    erw [hz (a ∘ (SimplexCategory.δ i).toOrderHom)]
    let g := EtaCech.face W (SimplexCategory.δ i).op a
    have e : F.map (∏ᶜ (W ∘ (a ∘ (SimplexCategory.δ i).toOrderHom)) : Over U).hom.op ≫ F.map g.left.op = F.map (baseArrow W a).op := by
      rw [← Functor.map_comp, ← op_comp]
      exact congrArg (fun t => F.map t.op) (Over.w g)
    exact ConcreteCategory.congr_hom e y
  have hxx : (term M W).map (SimplexCategory.δ (0 : Fin 2)) x =
      (term M W).map (SimplexCategory.δ (1 : Fin 2)) x := by
    apply (moduleIso M W hw 1).injective
    funext a
    have : IsAffine (intersection W 1 a).left := hi 1 a
    exact η_injective M ((compat 0 a).trans (compat 1 a).symm)
  obtain ⟨u,hu⟩ := aug_lift Γ(U.left, ⊤) Γ(totalSpace W, ⊤) (localModule M U) x hxx
  refine ⟨u,?_⟩
  have eq (a : Fin 1 → J) :
      F.map (baseArrow W a).op ((η M).app (op U) u) = F.map (baseArrow W a).op y := by
    have hu' : aug M W u = x := hu
    change ((associated X M).obj.map _) _ = _
    rw [← NatTrans.naturality_apply, ← moduleIso_aug M W hw, hu', hx, hz]
  apply (associated X M).isSeparated U _ hc
  intro Y g hg
  obtain ⟨i,k,rfl⟩ := (Sieve.mem_ofArrows_iff ..).mp hg
  let a : Fin 1 → J := fun _ => i
  let d : W i ⟶ ∏ᶜ (W ∘ a) := Pi.lift fun _ => 𝟙 (W i)
  have w : d.left ≫ baseArrow W a = (W i).hom := Over.w d
  change F.map _ _ = F.map _ _
  rw [← w, op_comp, op_comp, Functor.map_comp, Functor.map_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, eq]
end

section
open scoped Simplicial
attribute [local instance] localAlg coverAlgebra intersectionAlgebra
variable {X : Scheme.{u}} {U : X.Etale} {ι : Type u}
  (M : ModuleCat.{u} Γ(X, ⊤)) (V : ι → Over U)
  [Finite ι] [IsAffine U.left] (hv : ∀ i, IsAffine (V i).left.left)

def evalModule {n : ℕ} (a : Fin (n+1) → ι) :
    (term M V).obj ⦋n⦌ ⟶ (associated X M).obj.obj (op (intersection V n a)) :=
  AddCommGrpCat.ofHom ((Pi.evalAddMonoidHom _ a).comp (moduleIso M V hv n).toAddMonoidHom) ≫
    (η M).app (op (intersection V n a))

def moduleRow : term M V ⟶ EtaCech.cosimp V (associated X M) where
  app n := Pi.lift (fun a : Fin (n.len+1) → ι => evalModule M V hv a)
  naturality {m n} f := by
    apply Pi.hom_ext
    intro a
    rw [Category.assoc, Pi.lift_comp_π, Category.assoc]
    dsimp [EtaCech.cosimp, FormalCoproduct.cosimplicialObjectFunctor]
    erw [Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    ext x
    change (η M).app _ (moduleIso M V hv n.len ((term M V).map f x) a) =
      (associated X M).obj.map (EtaCech.face V f.op a).left.op
        ((η M).app _ (moduleIso M V hv m.len x (a ∘ f.toOrderHom)))
    rw [moduleIso_face]
    exact NatTrans.naturality_apply (η M) _ _

lemma moduleRow_iso (n : SimplexCategory) : IsIso ((moduleRow M V hv).app n) := by
  let D := EtaCech.values V (associated X M) n.len
  let g := (moduleRow M V hv).app n
  have hi (a : Fin (n.len+1) → ι) :
      Function.Bijective ((η M).app (op (intersection V n.len a))) := by
    have : IsAffine (intersection V n.len a).left :=
      affineProduct _ (V ∘ a) (fun i => hv (a i))
    exact ⟨η_injective M, η_surjective M⟩
  let e := (moduleIso M V hv n.len).toEquiv.trans
    (Equiv.piCongrRight fun a => Equiv.ofBijective _ (hi a))
  have hw (x : tensorLocal M V n.len) (a : Fin (n.len+1) → ι) :
      Pi.π D a (g x) = e x a :=
    ConcreteCategory.congr_hom (Pi.lift_comp_π (f := D) (fun b => evalModule M V hv b) a) x
  apply (ConcreteCategory.isIso_iff_bijective g).mpr
  constructor
  · intro x y eq
    apply e.injective
    funext a
    exact (hw x a).symm.trans ((congrArg (fun z => Pi.π D a z) eq).trans (hw y a))
  · intro y
    obtain ⟨x,hx⟩ := e.surjective (fun a => Pi.π D a y)
    refine ⟨x,?_⟩
    apply Concrete.limit_ext (Discrete.functor D)
    rintro ⟨a⟩
    exact (hw x a).trans (congrFun hx a)
end

lemma moduleRows (X : Scheme.{u}) (M : ModuleCat.{u} Γ(X, ⊤)) :
    HasAmitsurRows (associated X M) := by
  apply rowsOfCoverComparison
  intro U hu ι V hc hf hv
  have : ∀ n, IsIso ((moduleRow M V hv).app n) := moduleRow_iso M V hv
  have : IsIso (moduleRow M V hv) := NatIso.isIso_of_isIso_app _
  exact ⟨localModule M U, ⟨asIso (moduleRow M V hv)⟩⟩

theorem affine : Specs.GeoVolumeTwo.EtaQCoh.affine.{u} := by
  intro X _ M n hn
  exact affineVanishing _ (moduleRows X M) n hn

section
variable (X : Scheme.{u})

def imageOpen : X.Etale ⥤ X.Opens where
  obj U := ⟨Set.range U.hom, U.hom.isOpenMap.isOpen_range⟩
  map {U V} f := homOfLE (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f.left x, congrArg (fun g : U.left ⟶ X => g x) f.w⟩)

lemma opens_unique {Y : X.Etale} {U : X.Opens} (f g : Y ⟶ (opens X).obj U) : f = g := by
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono U.ι).mp
  exact f.w.trans g.w.symm

def imageAdj : imageOpen X ⊣ opens X := Adjunction.mkOfHomEquiv {
  homEquiv := fun Y U => {
    toFun := fun i => MorphismProperty.Over.homMk
      (IsOpenImmersion.lift U.ι Y.hom (by rintro _ ⟨x,rfl⟩; exact ⟨⟨_,i.le (show Y.hom x ∈ (imageOpen X).obj Y from ⟨x,rfl⟩)⟩,rfl⟩)) (IsOpenImmersion.lift_fac _ _ _) trivial
    invFun := fun f => homOfLE (by
      rintro _ ⟨x,rfl⟩
      have e : U.ι (f.left x) = Y.hom x := congrArg (fun g : Y.left ⟶ X => g x) f.w
      rw [← e]
      exact (f.left x).property)
    left_inv := fun _ => Subsingleton.elim _ _
    right_inv := fun _ => opens_unique X _ _ }
  homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
  homEquiv_naturality_right := by intros; apply opens_unique }

local instance : (opens X).IsRightAdjoint := (imageAdj X).isRightAdjoint

abbrev zarSite := Opens.grothendieckTopology X.toTopCat

local instance opensCont : (opens X).IsContinuous (zarSite X) X.smallEtaleTopology := by
  rw [Functor.isContinuous_iff_coverPreserving]
  constructor
  intro U S h
  obtain ⟨ι,V,f,rfl⟩ := S.exists_eq_ofArrows
  rw [Sieve.functorPushforward_ofArrows, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨W,g,⟨_,a,_,⟨i⟩,_⟩,hw⟩ := h x.val x.property
  exact Set.mem_iUnion.mpr ⟨i,⟨x.val,a.le hw⟩,Subtype.ext (Scheme.homOfLE_apply (f i).le ⟨x.val,a.le hw⟩)⟩

abbrev restrictZ := (opens X).sheafPushforwardContinuous AddCommGrpCat.{u}
  (zarSite X) X.smallEtaleTopology

abbrev extendZ := sheafToPresheaf (zarSite X) AddCommGrpCat.{u} ⋙
  (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (imageOpen X).op ⋙ presheafToSheaf X.smallEtaleTopology _

def restrictAdj : extendZ X ⊣ restrictZ X :=
  (((imageAdj X).op.whiskerLeft AddCommGrpCat.{u}).comp
    (sheafificationAdjunction X.smallEtaleTopology _)).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf (zarSite X) _) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)

instance : (restrictZ X).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (restrictAdj X)

def coeffIso (h : ok X) : (restrictZ X).obj (sheaf X h) ≅ Z X :=
  (fullyFaithfulSheafToPresheaf (zarSite X) AddCommGrpCat.{u}).preimageIso
    (NatIso.ofComponents (fun U => addForget.mapIso (Scheme.Opens.topIso (X := X) U.unop)) (by
      intro U V f
      change addForget.map (X.homOfLE f.unop.le).appTop ≫ addForget.map (Scheme.Opens.topIso (X := X) V.unop).hom =
        addForget.map (Scheme.Opens.topIso (X := X) U.unop).hom ≫ addForget.map (X.presheaf.map f)
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      simp only [Scheme.homOfLE_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
      congr 1))
end

lemma zarExact {X : Scheme.{u}} (S : ShortComplex (Sheaf (zarSite X) AddCommGrpCat.{u}))
    (h : ∀ U : X.Opens, IsAffineOpen U → (S.map (ev (zarSite X) U)).Exact) :
    S.Exact := by
  rw [ShortComplex.exact_iff_epi_toCycles]
  suffices Sheaf.IsLocallySurjective S.toCycles by infer_instance
  constructor
  intro U s x hx
  obtain ⟨_, ⟨V,hV,rfl⟩,hxV,hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  let i : V ⟶ U := homOfLE hVU
  refine ⟨V,i,?_,hxV⟩
  let E := ev.{u} (zarSite X) V
  let t : E.obj S.cycles := S.cycles.obj.map i.op s
  have hz : E.map S.g (E.map S.iCycles t) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← E.map_comp, S.iCycles_g, E.map_zero]
    rfl
  obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff _).mp (h V hV) _ hz
  refine ⟨y,?_⟩
  apply (AddCommGrpCat.mono_iff_injective (E.map S.iCycles)).mp (E.map_mono _)
  change E.map S.iCycles (E.map S.toCycles y) = E.map S.iCycles t
  rw [← ConcreteCategory.comp_apply, ← E.map_comp, S.toCycles_i]
  exact hy

section
variable {X : Scheme.{u}} {h : ok X} (I : InjectiveResolution (sheaf X h))

instance (Y : Scheme.{u}) : (restrictZ Y).Additive where
  map_add := by intros; rfl

abbrev restricted := ((restrictZ X).mapHomologicalComplex _).obj I.cocomplex

lemma restricted_positive (n : ℕ) : (restricted I).ExactAt (n+1) := by
  apply zarExact
  intro U hu
  let V := (opens X).obj U
  have : IsAffine V.left := hu
  exact (HomologicalComplex.exactAt_iff_isZero_homology
    (EtaCech.mapped (EtaCech.evalAt V) I) (n+1)).mpr
    (IsZero.of_iso (affineStructureClasses h V _ (Nat.succ_pos n)) (EtaCech.atIso I V _).symm)

abbrev restrictedAug : Z X ⟶ (restricted I).X 0 :=
  (coeffIso X h).inv ≫ (restrictZ X).map (I.ι.f 0)

lemma restricted_w : restrictedAug I ≫ (restricted I).d 0 1 = 0 := by
  change (_ ≫ (restrictZ X).map _) ≫ (restrictZ X).map (I.cocomplex.d 0 1) = 0
  rw [Category.assoc, ← Functor.map_comp, I.ι_f_zero_comp_complex_d, Functor.map_zero, comp_zero]

local instance restrictRight (Y : Scheme.{u}) : (restrictZ Y).IsRightAdjoint :=
  (restrictAdj Y).isRightAdjoint

def zarResolution : InjectiveResolution (Z X) where
  cocomplex := restricted I
  injective n := (restrictZ X).injective_obj (I.cocomplex.X n)
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨restrictedAug I, restricted_w I⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have he := I.exact₀.map_of_mono_of_preservesKernel (restrictZ X)
          (by dsimp; infer_instance) (by infer_instance)
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨he, by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (coeffIso X h).symm (Iso.refl _) (Iso.refl _)
          (by simp [restrictedAug]; rfl) (by simp [restricted])
      all_goals first | rfl | (change (restricted I).d 0 0 = 0; simp)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact restricted_positive I n
      · apply CochainComplex.exactAt_succ_single_obj⟩
end

section
variable {X : Scheme.{u}} {h : ok X} (I : InjectiveResolution (sheaf X h))
def topArrow (Y : Scheme.{u}) : (opens Y).obj ⊤ ≅ identityObject Y :=
  MorphismProperty.Over.isoMk Y.topIso (by simp [identityObject]; rfl)

def globalComparison :
    ((ev X.smallEtaleTopology (identityObject X)).mapHomologicalComplex _).obj I.cocomplex ≅
    ((ev (zarSite X) ⊤).mapHomologicalComplex _).obj (zarResolution I).cocomplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (I.cocomplex.X q).obj.mapIso (topArrow X).op)
    (by intro i j hij; exact (I.cocomplex.d i j).hom.naturality (topArrow X).hom.op)

def comparison (n : ℕ) : (et X n).obj (sheaf X h) ≅ (zar X n).obj (Z X) :=
  I.isoRightDerivedObj (Derived.sections AddCommGrpCat.{u} X) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (globalComparison I) ≪≫
    ((zarResolution I).isoRightDerivedObj (AdvancedHomologicalAlgebra.SheafTheory.abelianSections X.toTopCat ⊤) n).symm

lemma comparison_canonical (n : ℕ) : compares X h n (comparison I n).hom := by
  refine ⟨I, zarResolution I, fun q => 𝟙 _, (globalComparison I).hom, ?_, ?_, ?_, rfl⟩
  · intro U
    have eq := (coeffIso X h).hom_inv_id_assoc ((restrictZ X).map (I.ι.f 0))
    rw [NatTrans.id_app, Category.comp_id]
    exact (NatTrans.congr_app ((sheafToPresheaf (zarSite X) _).congr_map eq) (op U)).symm
  · intro q j
    rw [Category.id_comp, Category.comp_id]
    rfl
  · intro q
    rw [op_id, NatTrans.id_app, Category.id_comp]
    erw [((zarResolution I).cocomplex.X q).obj.map_id (op ⊤), Category.comp_id]
    rfl

lemma comparison_natural (n : ℕ) (f : sheaf X h ⟶ sheaf X h) (g : Z X ⟶ Z X)
    (hfg : (restrictZ X).map f ≫ (coeffIso X h).hom = (coeffIso X h).hom ≫ g) :
    (et X n).map f ≫ (comparison I n).hom = (comparison I n).hom ≫ (zar X n).map g := by
  let a := InjectiveResolution.desc f I I
  let b := ((restrictZ X).mapHomologicalComplex _).map a
  let E := Derived.sections AddCommGrpCat.{u} X
  let D := AdvancedHomologicalAlgebra.SheafTheory.abelianSections X.toTopCat ⊤
  have ha : I.ι.f 0 ≫ a.f 0 = f ≫ I.ι.f 0 := InjectiveResolution.desc_commutes_zero ..
  have hb : (zarResolution I).ι.f 0 ≫ b.f 0 = g ≫ (zarResolution I).ι.f 0 := by
    change restrictedAug I ≫ (restrictZ X).map (a.f 0) = g ≫ restrictedAug I
    have hi : (coeffIso X h).inv ≫ (restrictZ X).map f = g ≫ (coeffIso X h).inv := by
      rw [← cancel_mono (coeffIso X h).hom, Category.assoc, hfg, Iso.inv_hom_id_assoc,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    unfold restrictedAug
    rw [Category.assoc, ← Functor.map_comp, ha, Functor.map_comp, ← Category.assoc,
      hi, Category.assoc]
  have hc : (E.mapHomologicalComplex _).map a ≫ (globalComparison I).hom =
      (globalComparison I).hom ≫ (D.mapHomologicalComplex _).map b := by
    ext i : 1
    exact ((a.f i).hom.naturality (topArrow X).hom.op).symm
  have hd := (HomologicalComplex.homologyFunctor _ _ n).congr_map hc
  rw [Functor.map_comp, Functor.map_comp] at hd
  dsimp only [comparison, Iso.trans_hom, Iso.symm_hom, et, zar, Functor.mapIso_hom]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc f I I a ha,
    Category.assoc, Category.assoc,
    InjectiveResolution.isoRightDerivedObj_inv_naturality g (zarResolution I) (zarResolution I) b hb D n]
  simp only [Functor.comp_map]
  rw [← Category.assoc _ _ (InjectiveResolution.isoRightDerivedObj _ _ _).inv,
    ← hd, Category.assoc]
end
section
variable {X : Scheme.{u}} {h : ok X} (I : InjectiveResolution (sheaf X h))
  {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (n : ℕ)

lemma comparison_frob {l : ℕ} (hl : Nat.Prime l) [CharP k l] :
    (et X n).map (etFrob p hl h) ≫ (comparison I n).hom =
    (comparison I n).hom ≫ (zar X n).map (zarFrob p hl) := by
  apply comparison_natural
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  ext x
  exact map_pow (Scheme.Opens.topIso (X := X) U.unop).hom.hom
    (show Γ((show X.Opens from U.unop).toScheme, ⊤) from x) l

lemma comparison_scalar (a : k) :
    (et X n).map (etScalar p h a) ≫ (comparison I n).hom =
    (comparison I n).hom ≫ (zar X n).map (zarScalar p a) := by
  apply comparison_natural
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  let U : X.Opens := W.unop
  ext x
  let y : Γ(U, ⊤) := x
  change U.topIso.hom.hom (((Scheme.ΓSpecIso _).inv ≫ (U.ι ≫ p).appTop) a * y) =
    (((Scheme.ΓSpecIso _).inv ≫ p.appTop) ≫ X.presheaf.map U.leTop.op) a * U.topIso.hom.hom y
  rw [map_mul]
  congr 1
  apply ConcreteCategory.congr_hom (f := ((Scheme.ΓSpecIso _).inv ≫ (U.ι ≫ p).appTop) ≫ U.topIso.hom)
  rw [Scheme.Hom.comp_appTop]
  simp only [Category.assoc, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  congr 2
end

section
variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) (n : ℕ)

abbrev structureResolution (Y : Scheme.{u}) :=
  InjectiveResolution.of (sheaf Y (structureSheaf Y))

def curveModel (fin : Module.Finite k (coh p n))
    (van : 1 < n → IsZero ((et X n).obj (sheaf X (structureSheaf X)))) : Model p n :=
  modelOfComparison p n _ (comparison (structureResolution X) n)
    (comparison_canonical _ _) (comparison_scalar _ _ _) fin van

lemma curveModel_frob (fin : Module.Finite k (coh p n))
    (van : 1 < n → IsZero ((et X n).obj (sheaf X (structureSheaf X))))
    {l : ℕ} (hl : Nat.Prime l) [CharP k l] :
    Frob (curveModel p n fin van) l (etFrob p hl (structureSheaf X)) :=
  frobenius_of_naturality _ _ (comparison_frob (structureResolution X) p n hl)

lemma twoAffineVanishing (U V : X.Opens) (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (hw : IsAffineOpen (U ⊓ V)) (hc : U ⊔ V = ⊤)
    (hn : 1 < n) : IsZero ((et X n).obj (sheaf X (structureSheaf X))) := by
  cases n with
  | zero => omega
  | succ m =>
    let f : (opens X).obj U ⟶ identityObject X :=
      MorphismProperty.Over.homMk U.ι (by simp [identityObject]; rfl) trivial
    let g : (opens X).obj V ⟶ identityObject X :=
      MorphismProperty.Over.homMk V.ι (by simp [identityObject]; rfl) trivial
    let G := Scheme.Etale.forget X ⋙ Over.forget X
    have : Mono f := G.mono_of_mono_map (show Mono (G.map f) from inferInstanceAs (Mono U.ι))
    have : Mono g := G.mono_of_mono_map (show Mono (G.map g) from inferInstanceAs (Mono V.ι))
    apply twoOpenVanishing _ (structureAmitsur X _) f g _ hu hv _ m (by omega)
    · change Set.range U.ι ∪ Set.range V.ι = Set.univ
      rw [U.range_ι,V.range_ι]
      exact congrArg (fun W : X.Opens => (W : Set X)) hc
    · have pb := ((IsPullback.of_hasPullback f g).map (Scheme.Etale.forget X)).map (Over.forget X)
      exact IsAffine.iff_of_isIso (pb.isoPullback.hom ≫ (isPullback_opens_inf U V).isoPullback.inv) |>.mpr hw
end

section
open private polynomialCover from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private irreducibleClosed_subsingleton_of_dimension_one from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialRamification
open Specs.SchemeFoundations.RelativeProjectiveSpace
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

lemma projFiniteOpen (k : Type u) [Field k] [Infinite k] (n : ℕ)
    (S : Set (Proj (grading k n))) (hs : S.Finite) :
    ∃ U : (Proj (grading k n)).Opens, IsAffineOpen U ∧ S ⊆ U := by
  let := hs.to_subtype
  let P : S → Submodule k (grading k n 1) := fun x =>
    (x.val.asHomogeneousIdeal.toIdeal.restrictScalars k).comap (grading k n 1).subtype
  have hp (x : S) : P x ≠ ⊤ := by
    intro e
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((polynomialCover k n).ge (show x.val ∈ (⊤ : (Proj (grading k n)).Opens) from trivial))
    exact (Proj.mem_basicOpen _ _ _).mp hj
      (show (⟨X j,isHomogeneous_X _ _⟩ : grading k n 1) ∈ P x by rw [e]; trivial)
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  exact ⟨_, Proj.isAffineOpen_basicOpen _ _ f.property Nat.one_pos, fun x hx => hf ⟨x,hx⟩⟩

lemma finiteComplement {T : Type u} [TopologicalSpace T] [T0Space T]
    [TopologicalSpace.NoetherianSpace T] (hd : ∀ C ∈ irreducibleComponents T,
      topologicalKrullDim C = 1) {U : Set T} (ho : IsOpen U)
    (hu : ∀ C ∈ irreducibleComponents T, (C ∩ U).Nonempty) : Uᶜ.Finite := by
  have hfin (C : Set T) (hc : C ∈ irreducibleComponents T) : (C ∩ Uᶜ).Finite := by
    have : IrreducibleSpace C := isIrreducible_iff_irreducibleSpace.mp hc.1
    obtain ⟨x,hx,hxu⟩ := hu C hc
    have hcl : IsClosed ((Subtype.val : C → T) ⁻¹' Uᶜ) :=
      ho.isClosed_compl.preimage continuous_subtype_val
    obtain ⟨S,hS,hcS,hiS,eq⟩ :=
      TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hcl
    have hf : ((Subtype.val : C → T) ⁻¹' Uᶜ).Finite := by
      rw [eq]
      apply hS.sUnion
      intro Z hz
      apply Set.Subsingleton.finite
      apply irreducibleClosed_subsingleton_of_dimension_one (hd C hc) Z (hcS Z hz) (hiS Z hz)
      intro e
      have ha : (⟨x,hx⟩ : C) ∈ ⋃₀ S := Set.mem_sUnion_of_mem (by rw [e]; trivial) hz
      rw [← eq] at ha
      exact ha hxu
    exact (hf.image Subtype.val).subset (fun y hy => ⟨⟨y,hy.1⟩,hy.2,rfl⟩)
  apply (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.biUnion hfin).subset
  intro x hx
  obtain ⟨C,hc,hxC⟩ := Set.mem_sUnion.mp
    ((sUnion_irreducibleComponents : ⋃₀ irreducibleComponents T = Set.univ).ge (Set.mem_univ x))
  exact Set.mem_biUnion hc ⟨hxC,hx⟩

lemma projPair {T : Scheme.{u}} [TopologicalSpace.NoetherianSpace T]
    (hd : ∀ C ∈ irreducibleComponents T, topologicalKrullDim C = 1)
    {k : Type u} [Field k] [Infinite k] {n : ℕ}
    (i : T ⟶ Proj (grading k n)) [IsClosedImmersion i] :
    ∃ U V : T.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  let s := irreducibleComponents T
  let a : s → T := fun C => C.property.1.nonempty.choose
  let : Finite s := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.to_subtype
  obtain ⟨W,hw,hs⟩ := projFiniteOpen k n _ (Set.finite_range (i ∘ a))
  let U := i ⁻¹ᵁ W
  have hf := finiteComplement hd U.isOpen (fun C hc =>
    ⟨a ⟨C,hc⟩,hc.1.nonempty.choose_spec,hs ⟨⟨C,hc⟩,rfl⟩⟩)
  obtain ⟨Z,hz,ht⟩ := projFiniteOpen k n _ (hf.image i)
  refine ⟨U,i ⁻¹ᵁ Z,hw.preimage i,hz.preimage i,eq_top_iff.mpr ?_⟩
  intro x _
  by_cases h : x ∈ U
  · exact Or.inl h
  · exact Or.inr (ht ⟨x,h,rfl⟩)
end

section
open Specs.SchemeFoundations.RelativeProjectiveSpace
variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

attribute [local instance] MvPolynomial.gradedAlgebra
lemma curvePair [IsAlgClosed k] (hp : IsSmoothProjectiveCurve p) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧ U ⊔ V = ⊤ := by
  have : IsProper p := SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp.2
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : AlgebraicGeometry.IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from p]; infer_instance⟩
  obtain ⟨n,i,hi,_⟩ := hp.2
  obtain ⟨e⟩ := SchemeFoundations.RelativeProjectiveSpace.projectiveSpecialization (CommRingCat.of k) n
  let j : X ⟶ Proj (grading k n) := i ≫ e.hom.left
  have : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (i ≫ e.hom.left))
  obtain ⟨U,V,hu,hv,hc⟩ := projPair hp.1.1.2.2 j
  exact ⟨U,V,hu,hv,hu.inf hv,hc⟩
end

section
variable {X Y : Scheme.{u}} (f : Y ⟶ X)

abbrev push := direct AddCommGrpCat.{u} EtaImages.continuity.1 f
local instance pushRight : (push f).IsRightAdjoint :=
  ((EtaImages.groups.1.1 EtaImages.continuity.1).some f).isRightAdjoint

instance pushInj : (push f).PreservesInjectiveObjects := by
  have := (EtaImages.groups.1.2.1 f).1
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((EtaImages.groups.1.1 EtaImages.continuity.1).some f)

instance pushAdd : (push f).Additive where
  map_add := by intros; rfl

def pullFunctions (h : ok X) (k : ok Y) : sheaf X h ⟶ (push f).obj (sheaf Y k) where
  hom := {
    app := fun U => addForget.map (pullback.fst U.unop.hom f).appTop
    naturality := by
      intro U V a
      change addForget.map a.unop.left.appTop ≫ addForget.map _ =
        addForget.map _ ≫ addForget.map ((change f).map a.unop).left.appTop
      rw [← Functor.map_comp, ← Functor.map_comp, ← Scheme.Hom.comp_appTop,
        ← Scheme.Hom.comp_appTop]
      congr 2
      exact (pullback.lift_fst _ _ _).symm
  }

lemma etExact (S : ShortComplex (AbSheaf X))
    (h : ∀ U : X.Etale, IsAffine U.left → (S.map (ev X.smallEtaleTopology U)).Exact) :
    S.Exact := by
  rw [ShortComplex.exact_iff_epi_toCycles]
  suffices Sheaf.IsLocallySurjective S.toCycles by infer_instance
  constructor
  intro U s
  let C := U.left.affineCover
  let A := fun i => Scheme.Etale.mk (C.f i ≫ U.hom)
  let t : ∀ i, A i ⟶ U := fun i => MorphismProperty.Over.homMk (C.f i) rfl trivial
  apply X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows A t)
  · apply (Sieve.generate_le_iff _ _).mpr
    rintro _ _ ⟨j⟩
    let V := A j
    have hV : IsAffine V.left := inferInstanceAs (IsAffine (C.X j))
    let i := t j
    let E := ev.{u} X.smallEtaleTopology V
    let t : E.obj S.cycles := S.cycles.obj.map i.op s
    have hz : E.map S.g (E.map S.iCycles t) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← E.map_comp, S.iCycles_g, E.map_zero]
      rfl
    obtain ⟨y,hy⟩ := (ShortComplex.ab_exact_iff _).mp (h V hV) _ hz
    refine ⟨y,?_⟩
    apply (AddCommGrpCat.mono_iff_injective (E.map S.iCycles)).mp (E.map_mono _)
    change E.map S.iCycles (E.map S.toCycles y) = E.map S.iCycles t
    rw [← ConcreteCategory.comp_apply, ← E.map_comp, S.toCycles_i]
    exact hy

  · apply (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨j,y,rfl⟩ := C.exists_eq x
    exact Set.mem_iUnion.mpr ⟨j,y,rfl⟩
end

section
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f] {k : ok Y}
  (J : InjectiveResolution (sheaf Y k))

attribute [local instance] pushRight

abbrev pushed := ((push f).mapHomologicalComplex _).obj J.cocomplex

lemma pushed_positive (n : ℕ) : (pushed f J).ExactAt (n+1) := by
  apply etExact
  intro U hu
  let V := (change f).obj U
  have hm : IsAffineHom (pullback.fst U.hom f) := MorphismProperty.pullback_fst _ _ ‹IsAffineHom f›
  have : IsAffine V.left := @isAffine_of_isAffineHom _ _ (pullback.fst U.hom f) hm hu
  exact (HomologicalComplex.exactAt_iff_isZero_homology
    (EtaCech.mapped (EtaCech.evalAt V) J) (n+1)).mpr
    (IsZero.of_iso (affineStructureClasses k V _ (Nat.succ_pos n)) (EtaCech.atIso J V _).symm)

omit [IsAffineHom f] in
lemma pushed_w : (push f).map (J.ι.f 0) ≫ (pushed f J).d 0 1 = 0 := by
  change (push f).map (J.ι.f 0) ≫ (push f).map (J.cocomplex.d 0 1) = 0
  rw [← Functor.map_comp, J.ι_f_zero_comp_complex_d, Functor.map_zero]

/-- Affine acyclicity on the inverse images of affine objects makes the pushed
resolution exact in positive degrees. -/
def pushResolution : InjectiveResolution ((push f).obj (sheaf Y k)) where
  cocomplex := pushed f J
  injective n := (push f).injective_obj (J.cocomplex.X n)
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(push f).map (J.ι.f 0), pushed_w f J⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · have he := J.exact₀.map_of_mono_of_preservesKernel (push f)
          (by dsimp; infer_instance) (by infer_instance)
        refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2
          ⟨he, by dsimp; infer_instance⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          (by simp; rfl) (by simp [pushed])
      all_goals first | rfl | (change (pushed f J).d 0 0 = 0; simp)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact pushed_positive f J n
      · apply CochainComplex.exactAt_succ_single_obj⟩

def pushGlobal :
    ((Derived.sections AddCommGrpCat.{u} X).mapHomologicalComplex _).obj
        (pushResolution f J).cocomplex ≅
    ((Derived.sections AddCommGrpCat.{u} Y).mapHomologicalComplex _).obj J.cocomplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (J.cocomplex.X q).obj.mapIso (overIdentity f).symm.op)
    (by intro i j hij; exact (J.cocomplex.d i j).hom.naturality (overIdentity f).inv.op)

def pushIso (n : ℕ) : (et X n).obj ((push f).obj (sheaf Y k)) ≅ (et Y n).obj (sheaf Y k) :=
  (pushResolution f J).isoRightDerivedObj (Derived.sections AddCommGrpCat.{u} X) n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (pushGlobal f J) ≪≫
    (J.isoRightDerivedObj (Derived.sections AddCommGrpCat.{u} Y) n).symm

lemma pushIso_natural (n : ℕ) (t : sheaf Y k ⟶ sheaf Y k) :
    (et X n).map ((push f).map t) ≫ (pushIso f J n).hom =
      (pushIso f J n).hom ≫ (et Y n).map t := by
  let a := InjectiveResolution.desc t J J
  let b := ((push f).mapHomologicalComplex _).map a
  let E := Derived.sections AddCommGrpCat.{u} X
  let D := Derived.sections AddCommGrpCat.{u} Y
  have ha : J.ι.f 0 ≫ a.f 0 = t ≫ J.ι.f 0 := InjectiveResolution.desc_commutes_zero ..
  have hb : (pushResolution f J).ι.f 0 ≫ b.f 0 =
      (push f).map t ≫ (pushResolution f J).ι.f 0 := by
    change (push f).map (J.ι.f 0) ≫ (push f).map (a.f 0) = _ ≫ (push f).map (J.ι.f 0)
    rw [← Functor.map_comp, ha, Functor.map_comp]
  have hc : (E.mapHomologicalComplex _).map b ≫ (pushGlobal f J).hom =
      (pushGlobal f J).hom ≫ (D.mapHomologicalComplex _).map a := by
    ext i : 1
    exact ((a.f i).hom.naturality (overIdentity f).inv.op).symm
  have hd := (HomologicalComplex.homologyFunctor _ _ n).congr_map hc
  rw [Functor.map_comp, Functor.map_comp] at hd
  dsimp only [pushIso, Iso.trans_hom, Iso.symm_hom, et, Functor.mapIso_hom]
  rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc _ (pushResolution f J)
      (pushResolution f J) b hb E n,
    Category.assoc, Category.assoc,
    InjectiveResolution.isoRightDerivedObj_inv_naturality t J J a ha D n]
  simp only [Functor.comp_map]
  rw [← Category.assoc _ _ (InjectiveResolution.isoRightDerivedObj _ _ _).inv,
    hd, Category.assoc]

def pullMap (h : ok X) (n : ℕ) : (et X n).obj (sheaf X h) ⟶ (et Y n).obj (sheaf Y k) :=
  (et X n).map (pullFunctions f h k) ≫ (pushIso f J n).hom

lemma pullMap_natural {h : ok X} (n : ℕ) (s : sheaf X h ⟶ sheaf X h)
    (t : sheaf Y k ⟶ sheaf Y k)
    (hs : s ≫ pullFunctions f h k = pullFunctions f h k ≫ (push f).map t) :
    (et X n).map s ≫ pullMap f J h n = pullMap f J h n ≫ (et Y n).map t := by
  unfold pullMap
  rw [← Category.assoc, ← Functor.map_comp, hs, Functor.map_comp, Category.assoc,
    pushIso_natural, Category.assoc]

lemma pullMap_project {h : ok X} (n : ℕ) (s : sheaf X h ⟶ sheaf X h)
    (t : sheaf Y k ⟶ sheaf Y k) (π : (push f).obj (sheaf Y k) ⟶ sheaf X h)
    (hs : pullFunctions f h k ≫ (push f).map t ≫ π = s) :
    pullMap f J h n ≫ (et Y n).map t ≫ (pushIso f J n).inv ≫ (et X n).map π = (et X n).map s := by
  unfold pullMap
  rw [Category.assoc, ← Category.assoc (pushIso f J n).hom, ← pushIso_natural,
    Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp, hs]
end

section
variable {X Y : Scheme.{u}} {h : ok X} {k : ok Y}

private def pullOnOpens (f : Y ⟶ X)
    {F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (t : F ⟶ (change f).op ⋙ G) :
    (opens X).op ⋙ F ⟶ (TopologicalSpace.Opens.map f.base).op ⋙ (opens Y).op ⋙ G where
  app U := t.app (op (EtaOpenTransport.E U.unop)) ≫
    G.map (EtaOpenTransport.j f U.unop).hom.op
  naturality := by
    intro U V a
    let i := EtaOpenTransport.inclusion a.unop.le
    let j := EtaOpenTransport.inclusion (f.preimage_mono a.unop.le)
    change F.map i.op ≫ t.app _ ≫ G.map (EtaOpenTransport.j f V.unop).hom.op =
      (t.app _ ≫ G.map (EtaOpenTransport.j f U.unop).hom.op) ≫ G.map j.op
    rw [← Category.assoc, t.naturality i.op, Category.assoc, Category.assoc]
    change t.app _ ≫ G.map ((change f).map i).op ≫ G.map (EtaOpenTransport.j f V.unop).hom.op = _
    rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun a => t.app _ ≫ G.map a.op)
      (EtaOpenTransport.naturality f a.unop.le).symm

private lemma pullOnOpens_comm (f : Y ⟶ X)
    {F F' : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {G G' : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (s : F ⟶ (change f).op ⋙ G) (t : F' ⟶ (change f).op ⋙ G') (d : F ⟶ F') (e : G ⟶ G')
    (w : s ≫ Functor.whiskerLeft (change f).op e = d ≫ t) :
    pullOnOpens f s ≫ Functor.whiskerLeft (TopologicalSpace.Opens.map f.base).op
      (Functor.whiskerLeft (opens Y).op e) =
    Functor.whiskerLeft (opens X).op d ≫ pullOnOpens f t := by
  apply NatTrans.ext
  funext U
  let V := EtaOpenTransport.E U.unop
  let i := (EtaOpenTransport.j f U.unop).hom
  have wi : s.app (op V) ≫ e.app ((change f).op.obj (op V)) = d.app (op V) ≫ t.app (op V) :=
    NatTrans.congr_app w (op V)
  change (s.app (op V) ≫ G.map i.op) ≫ e.app _ = d.app (op V) ≫ t.app (op V) ≫ G'.map i.op
  rw [Category.assoc, e.naturality, ← Category.assoc, wi, Category.assoc]

private lemma pullOnOpens_top (f : Y ⟶ X)
    {F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}} {G : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (t : F ⟶ (change f).op ⋙ G) :
    (t.app (op (identityObject X)) ≫ G.map (overIdentity f).inv.op) ≫
        G.map (EtaOpenTransport.r Y).op =
      F.map (EtaOpenTransport.r X).op ≫ (pullOnOpens f t).app (op ⊤) := by
  let i := EtaOpenTransport.r X
  change _ = F.map i.op ≫ t.app _ ≫ G.map (EtaOpenTransport.j f ⊤).hom.op
  rw [Category.assoc, ← Category.assoc (F.map i.op), t.naturality, Category.assoc]
  change _ = t.app _ ≫ G.map ((change f).map i).op ≫ G.map (EtaOpenTransport.j f ⊤).hom.op
  rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun a => t.app _ ≫ G.map a.op) (EtaOpenTransport.top f).symm

private lemma restrictAug_app (I : InjectiveResolution (sheaf X h)) (U : X.Opens) :
    (I.ι.f 0).hom.app (op (EtaOpenTransport.E U)) =
      addForget.map U.topIso.hom ≫ ((zarResolution I).ι.f 0).hom.app (op U) := by
  have eq := (coeffIso X h).hom_inv_id_assoc ((restrictZ X).map (I.ι.f 0))
  exact (NatTrans.congr_app ((sheafToPresheaf (zarSite X) _).congr_map eq) (op U)).symm

private lemma pullOnOpens_aug (f : Y ⟶ X) (I : InjectiveResolution (sheaf X h))
    (J : InjectiveResolution (sheaf Y k))
    (l : (I.cocomplex.X 0).obj ⟶ (change f).op ⋙ (J.cocomplex.X 0).obj)
    (hl : ∀ U : X.Etale, (I.ι.f 0).hom.app (op U) ≫ l.app (op U) =
      addForget.map (pullback.fst U.hom f).appTop ≫
        (J.ι.f 0).hom.app (op ((change f).obj U))) (U : X.Opens) :
    ((zarResolution I).ι.f 0).hom.app (op U) ≫ (pullOnOpens f l).app (op U) =
      addForget.map (f.app U) ≫ ((zarResolution J).ι.f 0).hom.app (op (f ⁻¹ᵁ U)) := by
  let V := EtaOpenTransport.E U
  let W := EtaOpenTransport.E (f ⁻¹ᵁ U)
  let j : W ⟶ (change f).obj V := (EtaOpenTransport.j f U).hom
  have hj : addForget.map j.left.appTop ≫ (J.ι.f 0).hom.app (op W) =
      (J.ι.f 0).hom.app (op ((change f).obj V)) ≫ (J.cocomplex.X 0).obj.map j.op :=
    (J.ι.f 0).hom.naturality j.op
  have hs : addForget.map (pullback.fst V.hom f).appTop ≫ addForget.map j.left.appTop ≫
      addForget.map (f ⁻¹ᵁ U).topIso.hom = addForget.map U.topIso.hom ≫ addForget.map (f.app U) := by
    have hsec := addForget.congr_map (EtaOpenTransport.sections f U)
    simp only [Functor.map_comp] at hsec
    exact hsec
  rw [← cancel_epi (addForget.map U.topIso.hom), ← Category.assoc, ← restrictAug_app]
  change (I.ι.f 0).hom.app (op V) ≫ l.app (op V) ≫ (J.cocomplex.X 0).obj.map j.op = _
  rw [← Category.assoc, hl, Category.assoc, ← hj, restrictAug_app J,
    ← Category.assoc (addForget.map U.topIso.hom), ← hs]
  simp only [Category.assoc]

lemma transportPull (f : Y ⟶ X) (I : InjectiveResolution (sheaf X h))
    (J : InjectiveResolution (sheaf Y k)) (n : ℕ)
    (a : (et X n).obj (sheaf X h) ⟶ (et Y n).obj (sheaf Y k))
    (l : ∀ q : ℕ, (I.cocomplex.X q).obj ⟶ (change f).op ⋙ (J.cocomplex.X q).obj)
    (g : ((ev X.smallEtaleTopology (identityObject X)).mapHomologicalComplex _).obj I.cocomplex ⟶
      ((ev Y.smallEtaleTopology (identityObject Y)).mapHomologicalComplex _).obj J.cocomplex)
    (hl : ∀ U : X.Etale, (I.ι.f 0).hom.app (op U) ≫ (l 0).app (op U) =
      addForget.map (pullback.fst U.hom f).appTop ≫
        (J.ι.f 0).hom.app (op ((change f).obj U)))
    (hd : ∀ q r, l q ≫ Functor.whiskerLeft (change f).op (J.cocomplex.d q r).hom =
      (I.cocomplex.d q r).hom ≫ l r)
    (hg : ∀ q, g.f q = (I.cocomplex.X q).obj.map (𝟙 (identityObject X)).op ≫
      (l q).app (op (identityObject X)) ≫ (J.cocomplex.X q).obj.map (overIdentity f).inv.op)
    (ha : a = (I.isoRightDerivedObj (ev X.smallEtaleTopology (identityObject X)) n).hom ≫
      HomologicalComplex.homologyMap g n ≫
      (J.isoRightDerivedObj (ev Y.smallEtaleTopology (identityObject Y)) n).inv) :
    ∃ b, zPull f n b ∧ a ≫ (comparison J n).hom = (comparison I n).hom ≫ b := by
  let z := fun q => pullOnOpens f (l q)
  have hz (q r : ℕ) :
      z q ≫ Functor.whiskerLeft (TopologicalSpace.Opens.map f.base).op
        ((zarResolution J).cocomplex.d q r).hom =
        ((zarResolution I).cocomplex.d q r).hom ≫ z r :=
    pullOnOpens_comm f (l q) (l r) _ _ (hd q r)
  let b : ((ev (zarSite X) ⊤).mapHomologicalComplex _).obj (zarResolution I).cocomplex ⟶
      ((ev (zarSite Y) ⊤).mapHomologicalComplex _).obj (zarResolution J).cocomplex :=
    { f := fun q => (z q).app (op ⊤)
      comm' := fun i j _ => NatTrans.congr_app (hz i j) (op ⊤) }
  refine ⟨((zarResolution I).isoRightDerivedObj (AdvancedHomologicalAlgebra.SheafTheory.abelianSections X.toTopCat ⊤) n).hom ≫
    HomologicalComplex.homologyMap b n ≫
    ((zarResolution J).isoRightDerivedObj (AdvancedHomologicalAlgebra.SheafTheory.abelianSections Y.toTopCat ⊤) n).inv, ?_, ?_⟩
  · refine ⟨zarResolution I,zarResolution J,z,b,pullOnOpens_aug f I J (l 0) hl,hz,?_,rfl⟩
    intro q
    rw [op_id, op_id]
    erw [((zarResolution I).cocomplex.X q).obj.map_id (op ⊤),
      ((zarResolution J).cocomplex.X q).obj.map_id (op ⊤), Category.id_comp, Category.comp_id]
  · have hc : g ≫ (globalComparison J).hom = (globalComparison I).hom ≫ b := by
      ext q : 1
      change g.f q ≫ _ = _
      rw [hg, op_id, (I.cocomplex.X q).obj.map_id, Category.id_comp]
      exact pullOnOpens_top f (l q)
    have hd' := (HomologicalComplex.homologyFunctor _ _ n).congr_map hc
    rw [Functor.map_comp, Functor.map_comp] at hd'
    let H := HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.up ℕ) n
    let E := I.isoRightDerivedObj (ev X.smallEtaleTopology (identityObject X)) n
    let F := J.isoRightDerivedObj (ev Y.smallEtaleTopology (identityObject Y)) n
    let M := (zarResolution I).isoRightDerivedObj (AdvancedHomologicalAlgebra.SheafTheory.abelianSections X.toTopCat ⊤) n
    let N := (zarResolution J).isoRightDerivedObj (AdvancedHomologicalAlgebra.SheafTheory.abelianSections Y.toTopCat ⊤) n
    rw [ha]
    change (E.hom ≫ H.map g ≫ F.inv) ≫ F.hom ≫ H.map (globalComparison J).hom ≫ N.inv =
      (E.hom ≫ H.map (globalComparison I).hom ≫ M.inv) ≫ M.hom ≫ H.map b ≫ N.inv
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (H.map g), hd', Category.assoc]
end

section
variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f] {h : ok X} {k : ok Y}
  (I : InjectiveResolution (sheaf X h)) (J : InjectiveResolution (sheaf Y k))

lemma pullMap_induced (n : ℕ) :
    etPull f h k n (pullMap f J h n) ∧
      ∃ b, zPull f n b ∧ pullMap f J h n ≫ (comparison J n).hom = (comparison I n).hom ≫ b := by
  let L := pushResolution f J
  let d := InjectiveResolution.desc (pullFunctions f h k) L I
  let l : ∀ q : ℕ, (I.cocomplex.X q).obj ⟶ (change f).op ⋙ (J.cocomplex.X q).obj :=
    fun q => (d.f q).hom
  let E := Derived.sections AddCommGrpCat.{u} X
  let D := Derived.sections AddCommGrpCat.{u} Y
  let g := (E.mapHomologicalComplex _).map d ≫ (pushGlobal f J).hom
  have hc : I.ι.f 0 ≫ d.f 0 = pullFunctions f h k ≫ L.ι.f 0 :=
    InjectiveResolution.desc_commutes_zero ..
  have hl (U : X.Etale) : (I.ι.f 0).hom.app (op U) ≫ (l 0).app (op U) =
      addForget.map (pullback.fst U.hom f).appTop ≫
        (J.ι.f 0).hom.app (op ((change f).obj U)) :=
    NatTrans.congr_app ((sheafToPresheaf X.smallEtaleTopology _).congr_map hc) (op U)
  have hd (q r : ℕ) : l q ≫ Functor.whiskerLeft (change f).op (J.cocomplex.d q r).hom =
      (I.cocomplex.d q r).hom ≫ l r :=
    (sheafToPresheaf X.smallEtaleTopology _).congr_map (d.comm q r)
  have hg (q : ℕ) : g.f q = (I.cocomplex.X q).obj.map (𝟙 (identityObject X)).op ≫
      (l q).app (op (identityObject X)) ≫ (J.cocomplex.X q).obj.map (overIdentity f).inv.op := by
    rw [op_id, (I.cocomplex.X q).obj.map_id, Category.id_comp]
    rfl
  have ha : pullMap f J h n = (I.isoRightDerivedObj E n).hom ≫
      HomologicalComplex.homologyMap g n ≫ (J.isoRightDerivedObj D n).inv := by
    dsimp only [pullMap, pushIso, Iso.trans_hom, Iso.symm_hom, et, Functor.mapIso_hom]
    rw [InjectiveResolution.isoRightDerivedObj_hom_naturality_assoc _ I L d hc E n]
    dsimp only [Functor.comp_map, g]
    rw [HomologicalComplex.homologyMap_comp, Category.assoc]
    rfl
  exact ⟨⟨I, J, l, g, hl, hd, hg, ha⟩, transportPull f I J n _ l g hl hd hg ha⟩
end

section
open scoped TensorProduct

/-- Identify a particular pullback after scalar extension by testing it
against all base-field linear projections. -/
lemma normalizePull {k K V W : Type u} [Field k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W] [Module K W]
    {P Q : AddCommGrpCat.{u}} (e : P ≅ AddCommGrpCat.of V) (d : Q ≅ AddCommGrpCat.of W)
    (C : (K ⊗[k] V) ≃ₗ[K] W)
    (s : k → (P ⟶ P)) (t : K → (Q ⟶ Q))
    (hs : ∀ a x, e.hom (s a x) = a • (show V from e.hom x))
    (ht : ∀ b y, d.hom (t b y) = b • (show W from d.hom y))
    (A : P ⟶ Q)
    (ha : ∀ a, s a ≫ A = A ≫ t (algebraMap k K a))
    (hr : ∀ L : K →ₗ[k] k, ∃ r : Q ⟶ P, ∀ b, A ≫ t b ≫ r = s (L b)) :
    ∃ B : (K ⊗[k] V) ≃ₗ[K] W, ∀ x : V, (e.inv ≫ A ≫ d.hom) x = B (1 ⊗ₜ[k] x) := by
  let a : V →+ W := (e.inv ≫ A ≫ d.hom).hom
  have ei (v : P) : e.inv (e.hom v) = v := ConcreteCategory.congr_hom e.hom_inv_id v
  have ie (x : V) : e.hom (e.inv x) = x := ConcreteCategory.congr_hom e.inv_hom_id x
  have di (v : Q) : d.inv (d.hom v) = v := ConcreteCategory.congr_hom d.hom_inv_id v
  have aa (c : k) (x : V) : a (c • x) = algebraMap k K c • a x := by
    have h₁ := hs c (e.inv x)
    rw [ie] at h₁
    change d.hom (A (e.inv (c • x))) = algebraMap k K c • (show W from d.hom (A (e.inv x)))
    rw [← h₁, ei, ← ht, ← ConcreteCategory.comp_apply (s c) A, ha]
    rfl
  have ar (L : K →ₗ[k] k) : ∃ R : W →+ V, ∀ b x, R (b • a x) = L b • x := by
    obtain ⟨r,hr'⟩ := hr L
    refine ⟨(d.inv ≫ r ≫ e.hom).hom,fun b x => ?_⟩
    change e.hom (r (d.inv (b • (show W from d.hom (A (e.inv x)))))) = L b • x
    rw [← ht, di, ← ConcreteCategory.comp_apply (t b) r, ← ConcreteCategory.comp_apply A,
      hr', hs, ie]
  obtain ⟨B,hB⟩ := EtaFieldLinear.extendWithProjections C a aa ar
  exact ⟨B, fun x => (hB x).symm⟩
end

section
variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K]

lemma affineHomExt {F G : AbSheaf X} {a b : F ⟶ G}
    (h : ∀ U : X.Etale, [IsAffine U.left] → a.hom.app (op U) = b.hom.app (op U)) :
    a = b := by
  let I := Scheme.AffineEtale.Spec X
  let T := I.sheafPushforwardContinuous AddCommGrpCat (Scheme.AffineEtale.topology X)
    X.smallEtaleTopology
  have : T.IsEquivalence := EtaBasis.affineComparison X _
  apply T.map_injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext A
  have : IsAffine (I.obj A.unop).left := by
    rw [show (I.obj A.unop).left = Spec A.unop.left.unop from rfl]
    infer_instance
  exact h (I.obj A.unop)

lemma fieldProjection (L : K →ₗ[k] k) :
    let Y := pullback p (specMap (k := k) K)
    let f := pullback.fst p (specMap (k := k) K)
    let q := pullback.snd p (specMap (k := k) K)
    ∃ π : (push f).obj (sheaf Y (structureSheaf Y)) ⟶ sheaf X (structureSheaf X),
      ∀ b : K, pullFunctions f (structureSheaf X) (structureSheaf Y) ≫
        (push f).map (etScalar q (structureSheaf Y) b) ≫ π = etScalar p (structureSheaf X) (L b) := by
  intro Y f q
  obtain ⟨π,hπ⟩ := EtaFieldProjection.projection k K X p L EtaImages.continuity.1
    (structureSheaf X) (structureSheaf Y)
  refine ⟨π,fun b => ?_⟩
  apply affineHomExt
  intro U hu
  apply ConcreteCategory.hom_ext
  intro x
  exact (hπ U x).1 b

lemma fieldScalar (a : k) :
    let Y := pullback p (specMap (k := k) K)
    let f := pullback.fst p (specMap (k := k) K)
    let q := pullback.snd p (specMap (k := k) K)
    etScalar p (structureSheaf X) a ≫ pullFunctions f (structureSheaf X) (structureSheaf Y) =
      pullFunctions f (structureSheaf X) (structureSheaf Y) ≫
        (push f).map (etScalar q (structureSheaf Y) (algebraMap k K a)) := by
  intro Y f q
  obtain ⟨_,hπ⟩ := EtaFieldProjection.projection k K X p 0 EtaImages.continuity.1
    (structureSheaf X) (structureSheaf Y)
  apply affineHomExt
  intro U hu
  apply ConcreteCategory.hom_ext
  intro x
  exact (hπ U x).2 a

lemma fieldFrob {l : ℕ} (hl : Nat.Prime l) [CharP k l] [CharP K l] :
    let Y := pullback p (specMap (k := k) K)
    let f := pullback.fst p (specMap (k := k) K)
    let q := pullback.snd p (specMap (k := k) K)
    etFrob p hl (structureSheaf X) ≫ pullFunctions f (structureSheaf X) (structureSheaf Y) =
      pullFunctions f (structureSheaf X) (structureSheaf Y) ≫
        (push f).map (etFrob q hl (structureSheaf Y)) := by
  intro Y f q
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  exact map_pow (pullback.fst U.unop.hom f).appTop.hom
    (show Γ(U.unop.left, ⊤) from x) l
end

local instance fieldAffine {k K : Type u} [Field k] [Field K] [Algebra k K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) :
    IsAffineHom (pullback.fst p (specMap (k := k) K)) :=
  MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsAffineHom (specMap (k := k) K)))

section
open scoped TensorProduct
variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
  (n : ℕ)

def coherentIso :
    (et X n).obj (sheaf X (structureSheaf X)) ≅ AddCommGrpCat.of (coh p n) :=
  comparison (structureResolution X) n ≪≫ zIso p n

lemma coherentIso_scalar (a : k) (x : (et X n).obj (sheaf X (structureSheaf X))) :
    (coherentIso p n).hom ((et X n).map (etScalar p (structureSheaf X) a) x) =
      a • (show coh p n from (coherentIso p n).hom x) := by
  have he := ConcreteCategory.congr_hom (comparison_scalar (structureResolution X) p n a) x
  simp only [coherentIso, Iso.trans_hom, ConcreteCategory.comp_apply] at he ⊢
  rw [he]
  exact zIso_scalar p n a _

variable (K : Type u) [Field K] [Algebra k K]

lemma normalizeFieldPull [CompactSpace X] [IsSeparated p] (fin : Module.Finite k (coh p n)) :
    let Y := pullback p (specMap (k := k) K)
    let f := pullback.fst p (specMap (k := k) K)
    let q := pullback.snd p (specMap (k := k) K)
    ∃ d : (K ⊗[k] coh p n) ≃ₗ[K] coh q n, ∀ x : coh p n,
      ((coherentIso p n).inv ≫ pullMap f (structureResolution Y) (structureSheaf X) n ≫
        (coherentIso q n).hom) x = d (1 ⊗ₜ[k] x) := by
  intro Y f q
  obtain ⟨C⟩ := EtaFieldLinear.equivalence (K := K) p n
  refine normalizePull (k := k) (K := K) (V := coh p n) (W := coh q n)
    (coherentIso p n) (coherentIso q n) C
    (fun a => (et X n).map (etScalar p (structureSheaf X) a))
    (fun b => (et Y n).map (etScalar q (structureSheaf Y) b))
    (coherentIso_scalar p n) (coherentIso_scalar q n) _ ?_ ?_
  · intro a
    exact pullMap_natural f (structureResolution Y) n _ _ (fieldScalar p K a)
  · intro L
    obtain ⟨π,hπ⟩ := fieldProjection p K L
    refine ⟨(pushIso f (structureResolution Y) n).inv ≫ (et X n).map π, fun b => ?_⟩
    exact pullMap_project f (structureResolution Y) n _ _ π (hπ b)

lemma curveExtension [CompactSpace X] [IsSeparated p]
    (fin : Module.Finite k (coh p n))
    (van : 1 < n → IsZero ((et X n).obj (sheaf X (structureSheaf X)))) :
    let Y := pullback p (specMap (k := k) K)
    let q := pullback.snd p (specMap (k := k) K)
    ∀ (fin' : Module.Finite K (coh q n))
      (van' : 1 < n → IsZero ((et Y n).obj (sheaf Y (structureSheaf Y)))),
      extendsTo (curveModel p n fin van) K (curveModel q n fin' van') := by
  intro Y q fin' van'
  let f := pullback.fst p (specMap (k := k) K)
  let I := structureResolution X
  let J := structureResolution Y
  let a := pullMap f J (structureSheaf X) n
  obtain ⟨ha,b,hb,comm⟩ := pullMap_induced f I J n
  obtain ⟨d,hd⟩ := normalizeFieldPull p n K fin
  refine ⟨a,b,d,ha,hb,comm,?_,?_⟩
  · change ∀ x : coh p n, ((zIso p n).inv ≫ b ≫ (zIso q n).hom) x = d (1 ⊗ₜ[k] x)
    have eq : (coherentIso p n).inv ≫ a ≫ (coherentIso q n).hom =
        (zIso p n).inv ≫ b ≫ (zIso q n).hom := by
      change ((zIso p n).inv ≫ (comparison I n).inv) ≫ a ≫
        (comparison J n).hom ≫ (zIso q n).hom = _
      rw [Category.assoc, ← Category.assoc a, comm, Category.assoc,
        Iso.inv_hom_id_assoc]
    rw [← eq]
    exact hd
  · intro l hl hc
    have : CharP K l := charP_of_injective_ringHom (algebraMap k K).injective l
    refine ⟨etFrob p hl (structureSheaf X),etFrob q hl (structureSheaf Y),
      curveModel_frob p n fin van hl, curveModel_frob q n fin' van' hl, ?_⟩
    exact pullMap_natural f J n _ _ (fieldFrob p K hl)
end

theorem curves : Specs.GeoVolumeTwo.EtaQCoh.curves.{u} := by
  intro k _ _ X p hp n
  have : IsProper p :=
    SchemeFoundations.ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp.2
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨U,V,hu,hv,hw,hc⟩ := curvePair p hp
  have fin := finiteProper p n
  have van := twoAffineVanishing n U V hu hv hw hc
  refine ⟨curveModel p n fin van, ?_, ?_⟩
  · intro l hl _
    exact ⟨_,curveModel_frob p n fin van hl⟩
  · intro K _ _
    let f := pullback.fst p (specMap (k := k) K)
    let q := pullback.snd p (specMap (k := k) K)
    have cover : (f ⁻¹ᵁ U) ⊔ (f ⁻¹ᵁ V) = ⊤ := by
      change f ⁻¹ᵁ (U ⊔ V) = ⊤
      rw [hc]
      rfl
    have van' := twoAffineVanishing n (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) (hu.preimage f)
      (hv.preimage f) (hw.preimage f) cover
    exact ⟨_, curveExtension p n K fin van (finiteProper q n) van'⟩
end GeoVolumeTwo.EtaQCoh
