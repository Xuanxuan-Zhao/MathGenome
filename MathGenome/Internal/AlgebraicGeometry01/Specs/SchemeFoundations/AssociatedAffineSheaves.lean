import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.Ring.Under.Basic
import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LeftExact

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open PrimeSpectrum (basicOpen)
open scoped TensorProduct ModuleCat.Algebra

universe u

namespace Specs.SchemeFoundations.AssociatedAffineSheaves

noncomputable section

abbrev AffineModule (R : CommRingCat.{u}) := (Spec R).Modules

def moduleFunctorType := ∀ R : CommRingCat.{u}, ModuleCat.{u} R ⥤ AffineModule R

def moduleFunctor : moduleFunctorType := tilde.functor

abbrev moduleSheaf {R : CommRingCat.{u}} (M : ModuleCat.{u} R) := (moduleFunctor R).obj M

abbrev sections {R : CommRingCat.{u}} (M : AffineModule R) :=
  (modulesSpecToSheaf.obj M).presheaf

def module_coordinates : Prop :=
  ∀ (R : CommRingCat.{u}) (M : ModuleCat.{u} R),
    IsIso (tilde.toOpen M ⊤) ∧
    (∀ f : R, IsLocalizedModule (.powers f) (tilde.toOpen M (basicOpen f)).hom) ∧
    (∀ p : PrimeSpectrum R, IsLocalizedModule p.asIdeal.primeCompl (tilde.toStalk M p).hom)

def module_restriction : Prop :=
  ∀ (R : CommRingCat.{u}) (M : ModuleCat.{u} R) (f g : R)
    (h : basicOpen g ≤ basicOpen f),
    tilde.toOpen M (basicOpen f) ≫ (sections (moduleSheaf M)).map (homOfLE h).op =
      tilde.toOpen M (basicOpen g)

def module_germ : Prop :=
  ∀ (R : CommRingCat.{u}) (M : ModuleCat.{u} R) (f : R)
    (p : PrimeSpectrum R) (hp : p ∈ basicOpen f) (m : M),
    (moduleSheaf M).presheaf.germ (basicOpen f) p hp (tilde.toOpen M (basicOpen f) m) =
      tilde.toStalk M p m

def module_morphisms : Prop :=
  ∀ (R : CommRingCat.{u}) (M N : ModuleCat.{u} R)
    (φ : moduleSheaf M ⟶ moduleSheaf N),
    ∃! a : M ⟶ N, (moduleFunctor R).map a = φ ∧
      a = (tilde.isoTop M).hom ≫ (moduleSpecΓFunctor.map φ) ≫ (tilde.isoTop N).inv

abbrev AlgebraSheaves (X : Scheme.{u}) := Under X.sheaf

def ringSheafPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  TopCat.Sheaf.pushforward CommRingCat.{u} f.base

def structureMap {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Y.sheaf ⟶ (ringSheafPushforward f).obj X.sheaf :=
  ⟨f.toLRSHom.toHom.c⟩

def algebraPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) :
    AlgebraSheaves X ⥤ AlgebraSheaves Y :=
  Under.post (ringSheafPushforward f) ⋙ Under.map (structureMap f)

def algebraSheafType := ∀ (R : CommRingCat.{u}), Under R → AlgebraSheaves (Spec R)

def algebraSheaf : algebraSheafType :=
  fun _ B => Under.mk (structureMap (Spec.map B.hom))

def algebraFunctorType := ∀ R : CommRingCat.{u}, Under R ⥤ AlgebraSheaves (Spec R)

/-- Evaluation with the global base ring identified with R. -/
def algebraΓ (R : CommRingCat.{u}) : AlgebraSheaves (Spec R) ⥤ Under R :=
  Under.post (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤)) ⋙
    Under.map (Scheme.ΓSpecIso R).inv

def algebraGlobal {R : CommRingCat.{u}} (B : Under R) :
    B.right ⟶ ((algebraΓ R).obj (algebraSheaf R B)).right :=
  (Scheme.ΓSpecIso B.right).inv

/-- The map from B to sections on U given by the constant fractions. -/
def algebraToOpen {R : CommRingCat.{u}} (B : Under R) (U : (Spec R).Opens) :
    B.right ⟶ (algebraSheaf R B).right.presheaf.obj (op U) :=
  algebraGlobal B ≫ (algebraSheaf R B).right.presheaf.map U.leTop.op

def algebraToStalk {R : CommRingCat.{u}} (B : Under R) (p : PrimeSpectrum R) :
    B.right ⟶ (algebraSheaf R B).right.presheaf.stalk p :=
  algebraGlobal B ≫ (algebraSheaf R B).right.presheaf.Γgerm p

def algebra_coordinates : Prop :=
  ∀ (R : CommRingCat.{u}) (B : Under R),
    IsIso (algebraGlobal B) ∧
    (∀ f : R,
      letI := (algebraToOpen B (basicOpen f)).hom.toAlgebra
      IsLocalization.Away (B.hom f) ((algebraSheaf R B).right.presheaf.obj (op (basicOpen f)))) ∧
    (∀ p : PrimeSpectrum R,
      letI := (algebraToStalk B p).hom.toAlgebra
      IsLocalization (p.asIdeal.primeCompl.map B.hom.hom) ((algebraSheaf R B).right.presheaf.stalk p))

def algebra_compatibility : Prop :=
  ∀ (R : CommRingCat.{u}) (B : Under R),
    (∀ (U V : (Spec R).Opens) (i : V ⟶ U),
      algebraToOpen B U ≫ (algebraSheaf R B).right.presheaf.map i.op = algebraToOpen B V) ∧
    (∀ (U : (Spec R).Opens) (p : PrimeSpectrum R) (hp : p ∈ U),
      algebraToOpen B U ≫ (algebraSheaf R B).right.presheaf.germ U p hp = algebraToStalk B p) ∧
    B.hom ≫ algebraGlobal B = ((algebraΓ R).obj (algebraSheaf R B)).hom

/-- The sectionwise localization maps determine the algebra morphism, including into an
arbitrary sheaf of algebras. -/
def algebra_morphisms : Prop :=
  ∀ (R : CommRingCat.{u}) (B : Under R) (F : AlgebraSheaves (Spec R))
    (a : B ⟶ (algebraΓ R).obj F),
    ∃! φ : algebraSheaf R B ⟶ F, algebraGlobal B ≫ ((algebraΓ R).map φ).right = a.right

def algebra_map_type (R : CommRingCat.{u}) (B C : Under R) (g : B ⟶ C)
    (φ : algebraSheaf R B ⟶ algebraSheaf R C) : Prop :=
  algebraGlobal B ≫ ((algebraΓ R).map φ).right = g.right ≫ algebraGlobal C

def moduleBaseChangeIsoType :=
  ∀ (R S : CommRingCat.{u}) (f : R ⟶ S),
    moduleFunctor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ moduleFunctor S

set_option synthInstance.maxHeartbeats 100000 in
def algebraPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    AlgebraSheaves Y ⥤ AlgebraSheaves X :=
  letI : Limits.HasPushouts (TopCat.Sheaf CommRingCat.{u} (X : TopCat)) :=
    inferInstanceAs (Limits.HasPushouts (Sheaf (Opens.grothendieckTopology (X : TopCat)) CommRingCat.{u}))
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  Under.post (TopCat.Sheaf.pullback CommRingCat.{u} f.base) ⋙ Under.pushout ((adj.homEquiv _ _).symm (structureMap f))

def algebraBaseChangeIsoType (F : algebraFunctorType.{u}) :=
  ∀ (R S : CommRingCat.{u}) (f : R ⟶ S),
    letI := f.hom.toAlgebra
    F R ⋙ algebraPullback (Spec.map f) ≅ CommRingCat.tensorProd R S ⋙ F S

def algebra_functorial : Prop :=
  ∃ F : algebraFunctorType.{u},
    ∃ e : ∀ (R : CommRingCat.{u}) (B : Under R), (F R).obj B ≅ algebraSheaf R B,
      ∀ (R : CommRingCat.{u}) (B C : Under R) (g : B ⟶ C),
        algebra_map_type R B C g ((e R B).inv ≫ (F R).map g ≫ (e R C).hom)

def module_pullback : Prop :=
  ∃ e : moduleBaseChangeIsoType.{u},
    ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (M : ModuleCat.{u} R) (m : M),
      let adj := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
      let eM := (e R S f).hom.app M
      (adj.homEquiv _ _ eM).app ⊤ (tilde.toOpen M ⊤ m) =
        tilde.toOpen ((ModuleCat.extendScalars f.hom).obj M) ⊤
          (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom (X := M) m)

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
def algebraPullbackAdj {X Y : Scheme.{u}} (f : X ⟶ Y) :
    algebraPullback f ⊣ algebraPushforward f := by
  letI : Limits.HasPushouts (TopCat.Sheaf CommRingCat.{u} (X : TopCat)) :=
    inferInstanceAs (Limits.HasPushouts (Sheaf (Opens.grothendieckTopology (X : TopCat)) CommRingCat.{u}))
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  let g := (adj.homEquiv _ _).symm (structureMap f)
  have h : adj.unit.app Y.sheaf ≫ (ringSheafPushforward f).map g = structureMap f :=
    (adj.homEquiv_unit _ _ g).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  refine ((Under.postAdjunctionLeft adj).comp (Under.mapPushoutAdj g)).ofNatIsoRight ?_
  refine NatIso.ofComponents (fun A => Under.isoMk (Iso.refl _) ?_) ?_
  · change (adj.unit.app Y.sheaf ≫ (ringSheafPushforward f).map (g ≫ A.hom)) ≫ 𝟙 _ =
      structureMap f ≫ (ringSheafPushforward f).map A.hom
    rw [Category.comp_id, Functor.map_comp, ← Category.assoc, h]
  · intro A B k
    apply Under.UnderMorphism.ext
    change (ringSheafPushforward f).map k.right ≫ 𝟙 _ =
      𝟙 _ ≫ (ringSheafPushforward f).map k.right
    simp

def algebra_pullback : Prop :=
  ∃ F : algebraFunctorType.{u},
    ∃ e : ∀ (R : CommRingCat.{u}) (B : Under R), (F R).obj B ≅ algebraSheaf R B,
      ∃ i : algebraBaseChangeIsoType F,
        (∀ (R : CommRingCat.{u}) (B C : Under R) (g : B ⟶ C),
          algebra_map_type R B C g ((e R B).inv ≫ (F R).map g ≫ (e R C).hom)) ∧
        ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (B : Under R) (b : B.right),
          letI := f.hom.toAlgebra
          let adj := algebraPullbackAdj (Spec.map f)
          let C := (CommRingCat.tensorProd R S).obj B
          let iB := (algebraPullback _).map (e R B).inv ≫ (i R S f).hom.app B ≫ (e S C).hom
          let t := adj.homEquiv _ _ iB
          ((algebraΓ R).map t).right (algebraGlobal B b) =
            algebraGlobal C ((1 : S) ⊗ₜ[R] (b : B))

abbrev contracted {R S : CommRingCat.{u}} (f : R ⟶ S) (q : PrimeSpectrum S) :=
  PrimeSpectrum.comap f.hom q

def localMap {R S : CommRingCat.{u}} (f : R ⟶ S) (q : PrimeSpectrum S) :
    Localization.AtPrime (contracted f q).asIdeal →+* Localization.AtPrime q.asIdeal :=
  Localization.localRingHom _ _ f.hom rfl

def module_stalk_tensor : Prop :=
  ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (M : ModuleCat.{u} R) (q : PrimeSpectrum S),
    let p := contracted f q
    let P := Localization.AtPrime p.asIdeal
    let Q := Localization.AtPrime q.asIdeal
    letI := f.hom.toAlgebra
    letI : Algebra P Q := (localMap f q).toAlgebra
    let Mp := LocalizedModule p.asIdeal.primeCompl M
    letI : Module P Mp :=
      inferInstanceAs (Module (Localization p.asIdeal.primeCompl) (LocalizedModule p.asIdeal.primeCompl M))
    let N := S ⊗[R] M
    let Nq := LocalizedModule q.asIdeal.primeCompl N
    letI : Module Q Nq :=
      inferInstanceAs (Module (Localization q.asIdeal.primeCompl) (LocalizedModule q.asIdeal.primeCompl N))
    ∃ e : Nq ≃ₗ[Q] Q ⊗[P] Mp, ∀ (s : S) (m : M),
      e (LocalizedModule.mkLinearMap q.asIdeal.primeCompl N (s ⊗ₜ[R] m)) =
        algebraMap S Q s ⊗ₜ[P] LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m

def algebra_stalk_tensor : Prop :=
  ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (B : Under R) (q : PrimeSpectrum S),
    let p := contracted f q
    let P := Localization.AtPrime p.asIdeal
    let Q := Localization.AtPrime q.asIdeal
    letI := f.hom.toAlgebra
    letI : Algebra P Q := (localMap f q).toAlgebra
    let Bp := LocalizedModule p.asIdeal.primeCompl B.right
    letI : Algebra P Bp := LocalizedModule.algebraOfIsLocalization P
    letI : Module P Bp := Algebra.toModule
    let C := S ⊗[R] B.right
    let Cq := LocalizedModule q.asIdeal.primeCompl C
    letI : Algebra Q Cq := LocalizedModule.algebraOfIsLocalization Q
    letI : Module Q Cq := Algebra.toModule
    ∃ e : Cq ≃ₐ[Q] Q ⊗[P] Bp, ∀ (s : S) (b : B.right),
      e (LocalizedModule.mkLinearMap q.asIdeal.primeCompl C (s ⊗ₜ[R] b)) =
        algebraMap S Q s ⊗ₜ[P] LocalizedModule.mkLinearMap p.asIdeal.primeCompl B.right b

/-- The map on local rings in the tensor comparison is the actual scheme stalk map. -/
def affine_stalk_map : Prop :=
  ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (q : PrimeSpectrum S),
    (Spec.stalkIso R (contracted f q)).hom ≫ CommRingCat.ofHom (localMap f q) ≫
      (Spec.stalkIso S q).inv = (Spec.map f).stalkMap q

/-- The ring structure on the localized module of an algebra gives the algebra sheaf stalk. -/
def algebra_stalk_identification : Prop :=
  ∀ (R : CommRingCat.{u}) (B : Under R) (p : PrimeSpectrum R),
    ∃ e : LocalizedModule p.asIdeal.primeCompl B.right ≃+*
        (algebraSheaf R B).right.presheaf.stalk p,
      ∀ b : B.right, e (LocalizedModule.mkLinearMap p.asIdeal.primeCompl B.right b) = algebraToStalk B p b

/-- The adjoint of the affine pullback comparison takes the germ of a numerator to
the germ of its scalar extension. The second map is the canonical pushforward-to-stalk map. -/
def module_pullback_stalk : Prop :=
  ∃ e : moduleBaseChangeIsoType.{u},
    ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (M : ModuleCat.{u} R) (q : PrimeSpectrum S) (m : M),
      let p := contracted f q
      let N := (ModuleCat.extendScalars f.hom).obj M
      let ψ := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
      let t := ψ.homEquiv _ _ ((e R S f).hom.app M)
      let α := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := (Spec R : TopCat)) p).map t.mapPresheaf
      let β := TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} (Spec.map f).base (moduleSheaf N).presheaf q
      β (α (tilde.toStalk M p m)) = tilde.toStalk N q
        (ModuleCat.ExtendRestrictScalarsAdj.Unit.map f.hom (X := M) m)

/-- The algebra pullback has the same comparison on germs, through ring homomorphisms. -/
def algebra_pullback_stalk : Prop :=
  ∃ F : algebraFunctorType.{u},
    ∃ e : ∀ (R : CommRingCat.{u}) (B : Under R), (F R).obj B ≅ algebraSheaf R B,
      ∃ i : algebraBaseChangeIsoType F,
        ∀ (R S : CommRingCat.{u}) (f : R ⟶ S) (B : Under R) (q : PrimeSpectrum S) (b : B.right),
          letI := f.hom.toAlgebra
          let C := (CommRingCat.tensorProd R S).obj B
          let p := contracted f q
          let adj := algebraPullbackAdj (Spec.map f)
          let iB := (algebraPullback _).map (e R B).inv ≫ (i R S f).hom.app B ≫ (e S C).hom
          let t := adj.homEquiv _ _ iB
          let α := (TopCat.Presheaf.stalkFunctor CommRingCat.{u} (X := (Spec R : TopCat)) p).map t.right.hom
          let β := TopCat.Presheaf.stalkPushforward CommRingCat.{u} (Spec.map f).base (algebraSheaf S C).right.presheaf q
          β (α (algebraToStalk B p b)) = algebraToStalk C q ((1 : S) ⊗ₜ[R] (b : B))

end

end Specs.SchemeFoundations.AssociatedAffineSheaves
