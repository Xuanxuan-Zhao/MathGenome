import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteFrameDualPullback
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeDifferentialSheaf (LocalFrame IsLocallyFreeOfRank)

universe u

namespace SchemeFoundations.FiniteFrameDualPullback

noncomputable section

variable {X Y : Scheme.{u}}

open private homOn_ext from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
open private homPresheafIso pullbackUnitIso_section isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private abbrev preimage (f : Y ⟶ X) := Opens.map f.base

private abbrev within {U V : X.Opens} (h : V ≤ U) : Over U := Over.mk (homOfLE h)

private abbrev intersectionFunctor (U : X.Opens) : X.Opens ⥤ Over U where
  obj V := within (V := V ⊓ U) inf_le_right
  map i := Over.homMk (homOfLE (inf_le_inf_right U (leOfHom i)))

private def intersectionFunctorIso (U : X.Opens) : intersectionFunctor U ≅ Over.star U :=
  NatIso.ofComponents (fun V ↦ Over.isoMk (IsLimit.conePointUniqueUpToIso
    (BinaryFan.IsLimit.mk (BinaryFan.mk (homOfLE (inf_le_right : V ⊓ U ≤ U))
      (homOfLE (inf_le_left : V ⊓ U ≤ V)))
      (fun p q ↦ homOfLE (le_inf (leOfHom q) (leOfHom p)))
      (fun _ _ ↦ Subsingleton.elim _ _) (fun _ _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ _ ↦ Subsingleton.elim _ _))
    (limit.isLimit (pair U V))) (Subsingleton.elim _ _))
    (fun _ ↦ CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))

private instance (U : X.Opens) :
    (intersectionFunctor U).IsContinuous (Opens.grothendieckTopology X)
      ((Opens.grothendieckTopology X).over U) :=
  Functor.isContinuous_of_iso (intersectionFunctorIso U).symm _ _

private abbrev intersectionPresheaf (N : X.Modules) (U : X.Opens) : TopCat.Presheaf Ab X :=
  (intersectionFunctor U).op ⋙ (Over.forget U).op ⋙ N.presheaf

private theorem intersection_isSheaf (N : X.Modules) (U : X.Opens) :
    (intersectionPresheaf N U).IsSheaf :=
  (((intersectionFunctor U).sheafPushforwardContinuous Ab _ _).obj
    ⟨_, (N.over U).isSheaf⟩).property

private abbrev intersectionModule (N : X.Modules) (U V : X.Opens) :
    Module Γ(X, V) Γ(N, V ⊓ U) :=
  Module.compHom _ (X.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op).hom

/-- The module with sections over an open given by the sections of `N`
over its intersection with `U`. -/
private abbrev onIntersection (N : X.Modules) (U : X.Opens) : X.Modules :=
  letI (V : X.Opensᵒᵖ) : Module (X.ringCatSheaf.obj.obj V) ((intersectionPresheaf N U).obj V) :=
    intersectionModule N U V.unop
  ⟨PresheafOfModules.ofPresheaf (intersectionPresheaf N U) (by
      intro V W i r s
      let h : W.unop ⊓ U ≤ V.unop ⊓ U := inf_le_inf_right U (leOfHom i.unop)
      let r' : Γ(X, V.unop) := r
      let iV : op V.unop ⟶ op (V.unop ⊓ U) := (homOfLE inf_le_left).op
      let iW : op W.unop ⟶ op (W.unop ⊓ U) := (homOfLE inf_le_left).op
      change N.presheaf.map (homOfLE h).op
          (X.presheaf.map iV r' • (show Γ(N, V.unop ⊓ U) from s)) =
        X.presheaf.map iW (X.presheaf.map i r') • N.presheaf.map (homOfLE h).op s
      rw [Scheme.Modules.map_smul]
      have he : X.presheaf.map iV ≫ X.presheaf.map (homOfLE h).op =
          X.presheaf.map i ≫ X.presheaf.map iW := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl
      exact congrArg (fun c : Γ(X, W.unop ⊓ U) ↦ c • N.presheaf.map (homOfLE h).op s)
        (congr($he r'))), intersection_isSheaf N U⟩

private lemma pullSection_naturality (f : Y ⟶ X) (M : X.Modules)
    {V U : X.Opens} (i : V ⟶ U) (m : Γ(M, U)) :
    LineBundles.pullbackSection f (M.presheaf.map i.op m) =
      ((Scheme.Modules.pullback f).obj M).presheaf.map ((preimage f).map i).op
        (LineBundles.pullbackSection f m) :=
  congr($(((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.naturality i.op) m)

private lemma pullSection_smul (f : Y ⟶ X) (M : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (m : Γ(M, U)) :
    LineBundles.pullbackSection f (r • m) = f.app U r • LineBundles.pullbackSection f m :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app_smul r m

private abbrev restrictTo {M : X.Modules} {V U : X.Opens} (h : V ≤ U)
    (s : Γ(M, U)) : Γ(M, V) :=
  M.presheaf.map (homOfLE h).op s

private lemma restrictTo_smul {M : X.Modules} {V U : X.Opens}
    (h : V ≤ U) (r : Γ(X, U)) (s : Γ(M, U)) :
    restrictTo h (r • s) = X.presheaf.map (homOfLE h).op r • restrictTo h s :=
  M.map_smul (homOfLE h) r s

private lemma restrictTo_comp {M : X.Modules} {V U W : X.Opens}
    (h : V ≤ U) (g : U ≤ W) (s : Γ(M, W)) :
    restrictTo h (restrictTo g s) = restrictTo (h.trans g) s := by
  simp only [restrictTo, ← Functor.map_comp_apply, ← op_comp]
  rfl

private lemma restrictTo_self {M : X.Modules} {U : X.Opens} (h : U ≤ U) (s : Γ(M, U)) :
    restrictTo h s = s := by
  change M.presheaf.map (𝟙 (op U)) s = s
  simp

private lemma local_naturality {M N : X.Modules} {U : X.Opens} (a : HomOn M N U)
    {V W : Over U} (i : V ⟶ W) (s : Γ(M, W.left)) :
    a.val.apply V (restrictTo (leOfHom i.left) s) =
      restrictTo (leOfHom i.left) (a.val.apply W s) :=
  congr($(a.val.naturality i.op) s)

private abbrev preimageOver (f : Y ⟶ X) {U : X.Opens} (V : Over U) : Over (f ⁻¹ᵁ U) :=
  (Over.post (preimage f)).obj V

private lemma pullSection_restrict (f : Y ⟶ X) {M : X.Modules}
    {V U : X.Opens} (h : V ≤ U) (s : Γ(M, U)) :
    LineBundles.pullbackSection f (restrictTo h s) =
      restrictTo (f.preimage_mono h) (LineBundles.pullbackSection f s) :=
  pullSection_naturality f M (homOfLE h) s

private lemma app_restrict (f : Y ⟶ X) {V U : X.Opens} (h : V ≤ U)
    (r : Γ(X, U)) :
    f.app V (X.presheaf.map (homOfLE h).op r) =
      Y.presheaf.map (homOfLE (f.preimage_mono h)).op (f.app U r) :=
  congr($(f.naturality (homOfLE h).op) r)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Adjunction data for lifting a local morphism. On any test open first
restrict the section to the intersection with `U`, then apply the local
morphism and pull back the result. -/
private def liftInput (f : Y ⟶ X) {M N : X.Modules} {U : X.Opens}
    (a : HomOn M N U) :
    M ⟶ (Scheme.Modules.pushforward f).obj
      (onIntersection ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U)) where
  val := PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom
        { toFun := fun s ↦
            LineBundles.pullbackSection f
              (a.val.apply (within (V := V.unop ⊓ U) inf_le_right)
                (restrictTo inf_le_left s))
          map_zero' := by
            change LineBundles.pullbackSection f
              (a.val.apply _ (restrictTo inf_le_left (0 : Γ(M, V.unop)))) = _
            simp +instances [restrictTo, LineBundleSpecs.AdditiveHomOn.apply, LineBundles.pullbackSection]
          map_add' := fun s t ↦ by
            change LineBundles.pullbackSection f
              (a.val.apply _ (restrictTo inf_le_left (s + t))) =
                LineBundles.pullbackSection f (a.val.apply _ (restrictTo inf_le_left s)) +
                LineBundles.pullbackSection f (a.val.apply _ (restrictTo inf_le_left t))
            simp +instances [restrictTo, LineBundleSpecs.AdditiveHomOn.apply, LineBundles.pullbackSection] }
      naturality V W i := by
        apply AddCommGrpCat.ext
        intro s
        let h : W.unop ⊓ U ≤ V.unop ⊓ U := inf_le_inf_right _ (leOfHom i.unop)
        let j : within (U := U) (V := W.unop ⊓ U) inf_le_right ⟶
            within (V := V.unop ⊓ U) inf_le_right := Over.homMk (homOfLE h)
        change LineBundles.pullbackSection f
          (a.val.apply (within (V := W.unop ⊓ U) inf_le_right)
            (restrictTo inf_le_left (restrictTo (leOfHom i.unop) s))) = _
        rw [restrictTo_comp, ← restrictTo_comp h inf_le_left, local_naturality a j,
          pullSection_restrict]
        rfl }
    (fun V r s ↦ by
      change LineBundles.pullbackSection f
        (a.val.apply _ (restrictTo inf_le_left (r • s))) = _
      rw [restrictTo_smul (M := M), a.map_smul, pullSection_smul, app_restrict]
      rfl)

private def liftToIntersection (f : Y ⟶ X) {M N : X.Modules} {U : X.Opens} (a : HomOn M N U) :
    (Scheme.Modules.pullback f).obj M ⟶ onIntersection ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (liftInput f a)

private abbrev intersectionApp {M N : X.Modules} {U : X.Opens} (a : M ⟶ onIntersection N U)
    (V : X.Opens) : Γ(M, V) ⟶ Γ(N, V ⊓ U) := a.app V

private def extract {M N : X.Modules} {U : X.Opens} (a : M ⟶ onIntersection N U) : HomOn M N U :=
  ⟨{ app V := intersectionApp a V.unop.left ≫
        N.presheaf.map (homOfLE (le_inf le_rfl (leOfHom V.unop.hom))).op
     naturality V W i := by
       apply AddCommGrpCat.ext
       intro s
       let h := leOfHom i.unop.left
       change restrictTo (le_inf le_rfl (leOfHom W.unop.hom))
           (intersectionApp a W.unop.left (restrictTo h s)) =
         restrictTo h (restrictTo (le_inf le_rfl (leOfHom V.unop.hom)) (intersectionApp a V.unop.left s))
       have hn := congr($(a.mapPresheaf.naturality i.unop.left.op) s)
       change intersectionApp a W.unop.left (restrictTo h s) =
         restrictTo (inf_le_inf_right U h) (intersectionApp a V.unop.left s) at hn
       rw [hn, restrictTo_comp (M := N), restrictTo_comp (M := N)] }, by
    intro V r s
    change restrictTo (le_inf le_rfl (leOfHom V.hom)) (intersectionApp a V.left (r • s)) =
      r • restrictTo (le_inf le_rfl (leOfHom V.hom)) (intersectionApp a V.left s)
    have h := a.app_smul r s
    let i : V.left ≤ V.left ⊓ U := le_inf le_rfl (leOfHom V.hom)
    let j : V.left ⊓ U ≤ V.left := inf_le_left
    change intersectionApp a V.left (r • s) =
      X.presheaf.map (homOfLE j).op r • intersectionApp a V.left s at h
    rw [h, restrictTo_smul (M := N)]
    congr 1
    exact (restrictTo_comp (M := unit X) i j r).trans (restrictTo_self (M := unit X) _ r)⟩

private def pullLocal (f : Y ⟶ X) {M N : X.Modules} {U : X.Opens} (a : HomOn M N U) :
    HomOn ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) :=
  extract (liftToIntersection f a)

private lemma pullLocal_apply (f : Y ⟶ X) {M N : X.Modules} {U : X.Opens}
    (a : HomOn M N U) (V : Over U) (s : Γ(M, V.left)) :
    (pullLocal f a).val.apply (preimageOver f V) (LineBundles.pullbackSection f s) =
      LineBundles.pullbackSection f (a.val.apply V s) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have he := (Adjunction.homEquiv_unit adj _ _ (liftToIntersection f a)).symm.trans
    ((adj.homEquiv _ _).apply_symm_apply (liftInput f a))
  have h := congr($(he).app V.left s)
  let k : V.left ≤ V.left ⊓ U := le_inf le_rfl (leOfHom V.hom)
  let j : V ⟶ within (V := V.left ⊓ U) inf_le_right := Over.homMk (homOfLE k)
  change (liftToIntersection f a).app (f ⁻¹ᵁ V.left) (LineBundles.pullbackSection f s) =
    LineBundles.pullbackSection f
      (a.val.apply (within (V := V.left ⊓ U) inf_le_right) (restrictTo inf_le_left s)) at h
  change restrictTo (f.preimage_mono k)
      ((liftToIntersection f a).app (f ⁻¹ᵁ V.left) (LineBundles.pullbackSection f s)) = _
  rw [h, ← pullSection_restrict]
  apply congrArg (LineBundles.pullbackSection f)
  have hn := local_naturality a j (restrictTo (M := M) inf_le_left s)
  change a.val.apply V (restrictTo k (restrictTo inf_le_left s)) = _ at hn
  rw [restrictTo_comp, restrictTo_self] at hn
  exact hn.symm

set_option backward.isDefEq.respectTransparency false in
private def extendLocal {M N : X.Modules} {U : X.Opens} (a : HomOn M N U) :
    M ⟶ onIntersection N U where
  val := PresheafOfModules.homMk
    (({ app V := M.presheaf.map (homOfLE inf_le_left : V.unop ⊓ U ⟶ V.unop).op
        naturality V W i := by
          change _ ≫ M.presheaf.map (homOfLE (inf_le_left : W.unop ⊓ U ≤ W.unop)).op =
            _ ≫ M.presheaf.map (homOfLE (inf_le_inf_right U (leOfHom i.unop))).op
          rw [← Functor.map_comp, ← Functor.map_comp]
          rfl } : M.presheaf ⟶ intersectionPresheaf M U) ≫
      Functor.whiskerLeft (intersectionFunctor U).op a.val)
    (fun V r s ↦ by
      change a.val.apply (within (V := V.unop ⊓ U) inf_le_right)
          (M.presheaf.map (homOfLE inf_le_left).op (r • s)) =
        X.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ U ≤ V.unop)).op r •
          (show Γ(N, V.unop ⊓ U) from
            a.val.apply (within (V := V.unop ⊓ U) inf_le_right) (restrictTo inf_le_left s))
      rw [Scheme.Modules.map_smul, a.map_smul]
      rfl)

private lemma extract_extendLocal {M N : X.Modules} {U : X.Opens} (a : HomOn M N U) :
    extract (extendLocal a) = a := by
  apply homOn_ext
  intro V s
  let k : V.left ≤ V.left ⊓ U := le_inf le_rfl (leOfHom V.hom)
  let j : V ⟶ within (V := V.left ⊓ U) inf_le_right := Over.homMk (homOfLE k)
  change restrictTo k (a.val.apply (within (V := V.left ⊓ U) inf_le_right)
      (restrictTo inf_le_left s)) = a.val.apply V s
  have hn := local_naturality a j (restrictTo (M := M) inf_le_left s)
  change a.val.apply V (restrictTo k (restrictTo inf_le_left s)) = _ at hn
  rw [restrictTo_comp, restrictTo_self] at hn
  exact hn.symm

/-- Local maps out of a pullback are determined by the pulled sections on
inverse images of all subopens of the given open. -/
private lemma pullLocal_ext (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules} {U : X.Opens}
    {a b : HomOn ((Scheme.Modules.pullback f).obj M) N (f ⁻¹ᵁ U)}
    (h : ∀ (V : Over U) (s : Γ(M, V.left)),
      a.val.apply (preimageOver f V) (LineBundles.pullbackSection f s) =
        b.val.apply (preimageOver f V) (LineBundles.pullbackSection f s)) : a = b := by
  rw [← extract_extendLocal a, ← extract_extendLocal b]
  congr 1
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply Scheme.Modules.hom_ext
  intro V
  apply AddCommGrpCat.ext
  intro s
  change a.val.apply (preimageOver f (within (V := V ⊓ U) inf_le_right))
      (restrictTo (f.preimage_mono inf_le_left) (LineBundles.pullbackSection f s)) =
    b.val.apply (preimageOver f (within (V := V ⊓ U) inf_le_right))
      (restrictTo (f.preimage_mono inf_le_left) (LineBundles.pullbackSection f s))
  rw [← pullSection_restrict f (inf_le_left : V ⊓ U ≤ V)]
  exact h _ _

open private mapHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private abbrev onUnit (f : Y ⟶ X) := (LineBundles.pullbackUnitIso f).hom

private def pullFunctional (f : Y ⟶ X) {M : X.Modules} {U : X.Opens}
    (a : HomOn M (unit X) U) :
    HomOn ((Scheme.Modules.pullback f).obj M) (unit Y) (f ⁻¹ᵁ U) :=
  mapHomOn (𝟙 _) (onUnit f) (pullLocal f a)

private abbrev value {M : X.Modules} {U : X.Opens} (a : HomOn M (unit X) U)
    (V : Over U) (s : Γ(M, V.left)) : Γ(X, V.left) := a.val.apply V s

private lemma pullFunctional_apply (f : Y ⟶ X) {M : X.Modules} {U : X.Opens}
    (a : HomOn M (unit X) U) (V : Over U) (s : Γ(M, V.left)) :
    value (pullFunctional f a) (preimageOver f V) (LineBundles.pullbackSection f s) =
      f.app V.left (value a V s) := by
  change (onUnit f).app (f ⁻¹ᵁ V.left)
    ((pullLocal f a).val.apply (preimageOver f V) (LineBundles.pullbackSection f s)) = _
  rw [pullLocal_apply]
  exact pullbackUnitIso_section f V.left (value a V s)

private lemma pullFunctional_add (f : Y ⟶ X) {M : X.Modules} {U : X.Opens}
    (a b : HomOn M (unit X) U) : pullFunctional f (a + b) =
      pullFunctional f a + pullFunctional f b := by
  apply pullLocal_ext f
  intro V s
  change value (pullFunctional f (a + b)) (preimageOver f V) (LineBundles.pullbackSection f s) =
    value (pullFunctional f a) (preimageOver f V) (LineBundles.pullbackSection f s) +
      value (pullFunctional f b) (preimageOver f V) (LineBundles.pullbackSection f s)
  rw [pullFunctional_apply, pullFunctional_apply, pullFunctional_apply]
  exact (f.app V.left).hom.map_add (value a V s) (value b V s)

private lemma pullFunctional_smul (f : Y ⟶ X) {M : X.Modules} {U : X.Opens}
    (r : Γ(X, U)) (a : HomOn M (unit X) U) :
    pullFunctional f (r • a) = f.app U r • pullFunctional f a := by
  apply pullLocal_ext f
  intro V s
  change value (pullFunctional f (r • a)) (preimageOver f V) (LineBundles.pullbackSection f s) = _
  rw [pullFunctional_apply]
  change f.app V.left (X.presheaf.map V.hom.op r * value a V s) =
    Y.presheaf.map (homOfLE (f.preimage_mono (leOfHom V.hom))).op (f.app U r) *
      (show Γ(Y, f ⁻¹ᵁ V.left) from
        value (pullFunctional f a) (preimageOver f V) (LineBundles.pullbackSection f s))
  exact ((f.app V.left).hom.map_mul _ _).trans
    (congrArg₂ (fun a b : Γ(Y, f ⁻¹ᵁ V.left) ↦ a * b)
      (app_restrict f (leOfHom V.hom) r) (pullFunctional_apply f a V s).symm)

private lemma pullFunctional_restrict (f : Y ⟶ X) {M : X.Modules} {U V : X.Opens}
    (i : V ⟶ U) (a : HomOn M (unit X) U) :
    pullFunctional f (a.restrict i) = (pullFunctional f a).restrict ((preimage f).map i) := by
  apply pullLocal_ext f
  intro W s
  change value (pullFunctional f (a.restrict i)) (preimageOver f W) (LineBundles.pullbackSection f s) =
    value (pullFunctional f a) (preimageOver f ((Over.map i).obj W)) (LineBundles.pullbackSection f s)
  rw [pullFunctional_apply, pullFunctional_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def pushFunctional (f : Y ⟶ X) (M : X.Modules) :
    homPresheaf M (unit X) ⟶ ((Scheme.Modules.pushforward f).obj
      (dual ((Scheme.Modules.pullback f).obj M))).val where
  app U := ModuleCat.ofHom
    (X := (homPresheaf M (unit X)).obj U)
    (Y := (((Scheme.Modules.pushforward f).obj (dual ((Scheme.Modules.pullback f).obj M))).val).obj U)
    { toFun := fun a ↦ (homToSheaf _ _).app (op (f ⁻¹ᵁ U.unop)) (pullFunctional f a)
      map_add' := fun a b ↦ by rw [pullFunctional_add]; exact map_add _ _ _
      map_smul' := fun r a ↦ by
        change (homToSheaf _ _).app (op (f ⁻¹ᵁ U.unop))
          (pullFunctional f ((show Γ(X, U.unop) from r) • a)) =
            f.app U.unop r • (homToSheaf _ _).app (op (f ⁻¹ᵁ U.unop)) (pullFunctional f a)
        rw [pullFunctional_smul]
        exact ((homToSheaf _ _).app (op (f ⁻¹ᵁ U.unop))).hom.map_smul _ _ }
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    symm
    change (dual ((Scheme.Modules.pullback f).obj M)).presheaf.map ((preimage f).map i.unop).op
      ((homToSheaf _ _).app (op (f ⁻¹ᵁ U.unop)) (pullFunctional f a)) =
      (homToSheaf _ _).app (op (f ⁻¹ᵁ V.unop)) (pullFunctional f
        ((show HomOn M (unit X) U.unop from a).restrict i.unop))
    rw [pullFunctional_restrict]
    exact (PresheafOfModules.naturality_apply (homToSheaf _ _)
      ((preimage f).map i.unop).op (pullFunctional f a)).symm

/-- Pullback of local linear functionals, assembled by adjunction. -/
private def dualComparison (f : Y ⟶ X) (M : X.Modules) :
    (Scheme.Modules.pullback f).obj (dual M) ⟶ dual ((Scheme.Modules.pullback f).obj M) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    ⟨(homPresheafIso M (unit X)).inv ≫ pushFunctional f M⟩

private abbrev dualSection {M : X.Modules} {U : X.Opens} (a : HomOn M (unit X) U) :
    Γ(dual M, U) := (homToSheaf M (unit X)).app (op U) a

private lemma dualComparison_section (f : Y ⟶ X) {M : X.Modules} {U : X.Opens}
    (a : HomOn M (unit X) U) :
    (dualComparison f M).app (f ⁻¹ᵁ U) (LineBundles.pullbackSection f (dualSection a)) =
      dualSection (pullFunctional f a) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let g : dual M ⟶ (Scheme.Modules.pushforward f).obj (dual ((Scheme.Modules.pullback f).obj M)) :=
    ⟨(homPresheafIso M (unit X)).inv ≫ pushFunctional f M⟩
  have he := (Adjunction.homEquiv_unit adj _ _ (dualComparison f M)).symm.trans
    ((adj.homEquiv _ _).apply_symm_apply g)
  have h := congr($(he).app U (dualSection a))
  refine h.trans ?_
  change (pushFunctional f M).app (op U)
      ((homPresheafIso M (unit X)).inv.app (op U) (dualSection a)) = _
  rw [show (homPresheafIso M (unit X)).inv.app (op U) (dualSection a) = a from
    congr($((homPresheafIso M (unit X)).hom_inv_id).app (op U) a)]
  rfl

private abbrev topOver (U : X.Opens) : Over U := Over.mk (𝟙 U)

private lemma eval_restrict {M N : X.Modules} {U : X.Opens} (a : HomOn M N U)
    (V : Over U) (s : Γ(M, U)) :
    a.val.apply V (restrictTo (leOfHom V.hom) s) =
      restrictTo (leOfHom V.hom) (a.val.apply (topOver U) s) :=
  local_naturality a (Over.homMk V.hom : V ⟶ topOver U) s

private abbrev atOpen {M N : X.Modules} {U : X.Opens} (a : HomOn M N U) (V : Over U) :
    Γ(M, V.left) →ₗ[Γ(X, V.left)] Γ(N, V.left) where
  toFun := a.val.apply V
  map_add' := fun s t ↦
    let g : Γ(M, V.left) ⟶ Γ(N, V.left) := a.val.app (op V)
    (ConcreteCategory.hom (C := Ab) g).map_add s t
  map_smul' := a.map_smul V

private def localOfLinear {M N : X.Modules} {U : X.Opens}
    (k : ∀ V : Over U, Γ(M, V.left) →ₗ[Γ(X, V.left)] Γ(N, V.left))
    (hk : ∀ {V W : Over U} (i : V ⟶ W) (s : Γ(M, W.left)),
      k V (restrictTo (leOfHom i.left) s) = restrictTo (leOfHom i.left) (k W s)) :
    HomOn M N U :=
  ⟨{ app V := AddCommGrpCat.ofHom (k V.unop).toAddMonoidHom
     naturality _ _ i := AddCommGrpCat.ext (hk i.unop) },
    fun V r s ↦ (k V).map_smul r s⟩

/-- Sections and local functionals satisfying the finite coordinate identities
on an open. The empty coordinate system expresses that the module is zero there. -/
private structure Coordinates (M : X.Modules) (U : X.Opens) (n : ℕ) where
  vector : Fin n → Γ(M, U)
  coord : Fin n → HomOn M (unit X) U
  pairing (k l : Fin n) :
    value (coord k) (topOver U) (vector l) =
      (if k = l then 1 else 0 : Γ(X, U))
  expansion (V : Over U) (s : Γ(M, V.left)) :
    ∑ k, value (coord k) V s •
      restrictTo (leOfHom V.hom) (vector k) = s

private lemma Coordinates.pairing_restrict {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : Coordinates M U n) (V : Over U) (k l : Fin n) :
    value (b.coord k) V (restrictTo (leOfHom V.hom) (b.vector l)) =
      (if k = l then 1 else 0 : Γ(X, V.left)) := by
  have h := eval_restrict (b.coord k) V (b.vector l)
  change value (b.coord k) V (restrictTo (leOfHom V.hom) (b.vector l)) =
    X.presheaf.map V.hom.op (value (b.coord k) (topOver U) (b.vector l)) at h
  rw [h, b.pairing]
  split <;> simp

private lemma frame_basis_restrict {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : LocalFrame M U n) (V : Over U) (k : Fin n) :
    restrictTo (leOfHom V.hom) (b.basis (topOver U) k) = b.basis V k :=
  b.map_basis (Over.homMk V.hom : V ⟶ topOver U) k

private lemma frame_coord_naturality {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : LocalFrame M U n) {V W : Over U} (i : V ⟶ W) (k : Fin n) (s : Γ(M, W.left)) :
    (b.basis V).coord k (restrictTo (leOfHom i.left) s) =
      X.presheaf.map i.left.op ((b.basis W).coord k s) := by
  have h : restrictTo (leOfHom i.left) s =
      ∑ j, X.presheaf.map i.left.op ((b.basis W).repr s j) • b.basis V j := by
    conv_lhs => rw [← (b.basis W).sum_repr s]
    change M.presheaf.map i.left.op (∑ j, (b.basis W).repr s j • b.basis W j) = _
    let g : Γ(M, W.left) ⟶ Γ(M, V.left) := M.presheaf.map i.left.op
    refine (map_sum (ConcreteCategory.hom (C := Ab) g) _ _).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change M.presheaf.map i.left.op ((b.basis W).repr s j • b.basis W j) = _
    exact (M.map_smul i.left ((b.basis W).repr s j) (b.basis W j)).trans
      (congrArg (fun t : Γ(M, V.left) ↦ X.presheaf.map i.left.op ((b.basis W).repr s j) • t)
        (b.map_basis i j))
  rw [h, map_sum]
  simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  rfl

private def coordinatesOfFrame {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : LocalFrame M U n) : Coordinates M U n where
  vector := b.basis (topOver U)
  coord k := localOfLinear (fun V ↦ (b.basis V).coord k)
    (fun i s ↦ frame_coord_naturality b i k s)
  pairing k l := by
    change (b.basis (topOver U)).coord k (b.basis (topOver U) l) = _
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  expansion V s := by
    change (∑ k, (b.basis V).repr s k • restrictTo (leOfHom V.hom) (b.basis (topOver U) k)) = _
    simp_rw [frame_basis_restrict b V]
    exact (b.basis V).sum_repr s

private def Coordinates.recompose {M : X.Modules} {U : X.Opens} {n : ℕ}
    (v : Fin n → Γ(M, U)) (a : Fin n → HomOn M (unit X) U) : HomOn M M U :=
  localOfLinear
    (fun V ↦ ∑ k, (LinearMap.toSpanSingleton Γ(X, V.left) Γ(M, V.left)
        (restrictTo (leOfHom V.hom) (v k))).comp (atOpen (a k) V))
    (by
      intro V W i s
      simp only [LinearMap.sum_apply]
      change (∑ k, value (a k) V (restrictTo (leOfHom i.left) s) •
          restrictTo (leOfHom V.hom) (v k)) =
        M.presheaf.map i.left.op
          (∑ k, value (a k) W s • restrictTo (leOfHom W.hom) (v k))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hv := local_naturality (a k) i s
      change value (a k) V (restrictTo (leOfHom i.left) s) =
        X.presheaf.map i.left.op (value (a k) W s) at hv
      rw [hv, M.map_smul]
      congr 1
      exact (restrictTo_comp (M := M) (leOfHom i.left) (leOfHom W.hom) (v k)).symm)

private lemma Coordinates.recompose_apply {M : X.Modules} {U : X.Opens} {n : ℕ}
    (v : Fin n → Γ(M, U)) (a : Fin n → HomOn M (unit X) U)
    (V : Over U) (s : Γ(M, V.left)) :
    (Coordinates.recompose v a).val.apply V s =
      ∑ k, value (a k) V s • restrictTo (leOfHom V.hom) (v k) := by
  change (∑ k, (LinearMap.toSpanSingleton Γ(X, V.left) Γ(M, V.left)
    (restrictTo (leOfHom V.hom) (v k))).comp (atOpen (a k) V)) s = _
  simp only [LinearMap.sum_apply]
  rfl

private def localIdentity (M : X.Modules) (U : X.Opens) : HomOn M M U :=
  localOfLinear (fun _ ↦ LinearMap.id) (fun _ _ ↦ rfl)

private lemma pullSection_sum {ι : Type*} (f : Y ⟶ X) {M : X.Modules} {U : X.Opens}
    (s : Finset ι) (v : ι → Γ(M, U)) :
    LineBundles.pullbackSection f (∑ i ∈ s, v i) =
      ∑ i ∈ s, LineBundles.pullbackSection f (v i) :=
  let g : Γ(M, U) ⟶ Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ U) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U
  map_sum (ConcreteCategory.hom (C := Ab) g) v s

private def Coordinates.pull {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : Coordinates M U n) (f : Y ⟶ X) :
    Coordinates ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U) n where
  vector k := LineBundles.pullbackSection f (b.vector k)
  coord k := pullFunctional f (b.coord k)
  pairing k l := by
    have h := pullFunctional_apply f (b.coord k) (topOver U) (b.vector l)
    change value (pullFunctional f (b.coord k)) (topOver (f ⁻¹ᵁ U))
      (LineBundles.pullbackSection f (b.vector l)) =
        f.app U (value (b.coord k) (topOver U) (b.vector l)) at h
    rw [h, b.pairing]
    split <;> simp
  expansion V s := by
    have h : Coordinates.recompose (fun k ↦ LineBundles.pullbackSection f (b.vector k))
        (fun k ↦ pullFunctional f (b.coord k)) =
        localIdentity ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ U) := by
      apply pullLocal_ext f
      intro W t
      rw [Coordinates.recompose_apply]
      change (∑ k, (show Γ(Y, f ⁻¹ᵁ W.left) from value (pullFunctional f (b.coord k)) (preimageOver f W)
          (LineBundles.pullbackSection f t)) •
            restrictTo (f.preimage_mono (leOfHom W.hom)) (LineBundles.pullbackSection f (b.vector k))) =
        LineBundles.pullbackSection f t
      conv_rhs => rw [← b.expansion W t, pullSection_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pullSection_smul]
      exact congrArg₂ (· • ·) (pullFunctional_apply f (b.coord k) W t)
        (pullSection_restrict f (leOfHom W.hom) (b.vector k)).symm
    have he := congrArg (fun a : HomOn _ _ (f ⁻¹ᵁ U) ↦ a.val.apply V s) h
    exact (Coordinates.recompose_apply _ _ V s).symm.trans he

private abbrev asFunctional {M : X.Modules} {U : X.Opens} (s : Γ(dual M, U)) :
    HomOn M (unit X) U := (homPresheafIso M (unit X)).inv.app (op U) s

private lemma asFunctional_dualSection {M : X.Modules} {U : X.Opens}
    (a : HomOn M (unit X) U) : asFunctional (dualSection a) = a :=
  congr($((homPresheafIso M (unit X)).hom_inv_id).app (op U) a)

private lemma dualSection_asFunctional {M : X.Modules} {U : X.Opens} (s : Γ(dual M, U)) :
    dualSection (asFunctional s) = s :=
  congr($((homPresheafIso M (unit X)).inv_hom_id).app (op U) s)

private lemma asFunctional_restrict {M : X.Modules} {V U : X.Opens} (i : V ⟶ U)
    (s : Γ(dual M, U)) :
    asFunctional (restrictTo (leOfHom i) s) = (asFunctional s).restrict i :=
  PresheafOfModules.naturality_apply (homPresheafIso M (unit X)).inv i.op s

private lemma dualSection_restrict {M : X.Modules} {V U : X.Opens} (i : V ⟶ U)
    (a : HomOn M (unit X) U) :
    dualSection (a.restrict i) = restrictTo (leOfHom i) (dualSection a) :=
  PresheafOfModules.naturality_apply (homToSheaf M (unit X)) i.op a

private abbrev topValue {M : X.Modules} {U : X.Opens}
    (a : HomOn M (unit X) U) (s : Γ(M, U)) : Γ(X, U) :=
  value a (topOver U) s

private lemma asFunctional_add {M : X.Modules} {U : X.Opens} (s t : Γ(dual M, U)) :
    asFunctional (s + t) = asFunctional s + asFunctional t :=
  ((homPresheafIso M (unit X)).inv.app (op U)).hom.map_add s t

private lemma asFunctional_smul {M : X.Modules} {U : X.Opens} (r : Γ(X, U)) (s : Γ(dual M, U)) :
    asFunctional (r • s) = r • asFunctional s :=
  ((homPresheafIso M (unit X)).inv.app (op U)).hom.map_smul r s

private def dualCoordinate {M : X.Modules} {U : X.Opens} (v : Γ(M, U)) :
    HomOn (dual M) (unit X) U :=
  localOfLinear
    (fun V ↦
      { toFun := fun s ↦ topValue (asFunctional s) (restrictTo (leOfHom V.hom) v)
        map_add' := fun s t ↦ by rw [asFunctional_add]; rfl
        map_smul' := fun r s ↦ by
          rw [asFunctional_smul]
          change (X.presheaf.map (𝟙 (op V.left)) r) *
              topValue (asFunctional s) (restrictTo (leOfHom V.hom) v) =
            r * topValue (asFunctional s) (restrictTo (leOfHom V.hom) v)
          simp })
    (by
      intro V W i s
      change topValue (asFunctional (restrictTo (leOfHom i.left) s))
          (restrictTo (leOfHom V.hom) v) =
        X.presheaf.map i.left.op (topValue (asFunctional s) (restrictTo (leOfHom W.hom) v))
      rw [asFunctional_restrict i.left s]
      let j : Over W.left := within (leOfHom i.left)
      change value (asFunctional s) j (restrictTo (leOfHom V.hom) v) = _
      have h := eval_restrict (asFunctional s) j (restrictTo (leOfHom W.hom) v)
      rw [restrictTo_comp] at h
      exact h)

private lemma value_sum {ι : Type*} {M : X.Modules} {U : X.Opens}
    (a : ι → HomOn M (unit X) U) (s : Finset ι) (V : Over U) (t : Γ(M, V.left)) :
    value (∑ i ∈ s, a i) V t = ∑ i ∈ s, value (a i) V t :=
  map_sum (show HomOn M (unit X) U →+ Γ(X, V.left) from
    { toFun := fun b ↦ value b V t
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }) a s

private lemma value_smul {M : X.Modules} {U : X.Opens} (a : HomOn M (unit X) U)
    (r : Γ(X, U)) (V : Over U) (s : Γ(M, V.left)) :
    value (r • a) V s = X.presheaf.map V.hom.op r * value a V s := rfl

private lemma Coordinates.dualExpansion {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : Coordinates M U n) (V : Over U) (a : HomOn M (unit X) V.left) :
    ∑ k, topValue a (restrictTo (leOfHom V.hom) (b.vector k)) •
      (b.coord k).restrict V.hom = a := by
  apply homOn_ext
  intro W s
  change value _ W s = value a W s
  rw [value_sum]
  simp only [value_smul]
  let T := (Over.map V.hom).obj W
  have hr (k : Fin n) : X.presheaf.map W.hom.op
      (topValue a (restrictTo (leOfHom V.hom) (b.vector k))) =
        value a W (restrictTo (leOfHom T.hom) (b.vector k)) := by
    have h := eval_restrict a W (restrictTo (leOfHom V.hom) (b.vector k))
    rw [restrictTo_comp] at h
    exact h.symm
  change (∑ k, X.presheaf.map W.hom.op
      (topValue a (restrictTo (leOfHom V.hom) (b.vector k))) *
        (show Γ(X, W.left) from value (b.coord k) T s)) = value a W s
  simp_rw [hr, mul_comm _ (show Γ(X, W.left) from value (b.coord _) T s)]
  change (∑ k, (show Γ(X, W.left) from value (b.coord k) T s) •
      atOpen a W (restrictTo (leOfHom T.hom) (b.vector k))) = _
  simp_rw [← (atOpen a W).map_smul]
  rw [← map_sum]
  exact congrArg (atOpen a W) (b.expansion T s)

private def Coordinates.dual {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : Coordinates M U n) : Coordinates (dual M) U n where
  vector k := dualSection (b.coord k)
  coord k := dualCoordinate (b.vector k)
  pairing k l := by
    change topValue (asFunctional (dualSection (b.coord l)))
      (restrictTo le_rfl (b.vector k)) = _
    rw [asFunctional_dualSection, restrictTo_self]
    change value (b.coord l) (topOver U) (b.vector k) = _
    rw [b.pairing]
    by_cases h : k = l
    · simp [h]
    · simp [h, Ne.symm h]
  expansion V s := by
    change (∑ k, topValue (asFunctional s)
        (restrictTo (leOfHom V.hom) (b.vector k)) •
          restrictTo (leOfHom V.hom) (dualSection (b.coord k))) = s
    simp_rw [← dualSection_restrict V.hom]
    let φ : HomOn M (unit X) V.left →ₗ[Γ(X, V.left)] Γ(LineBundleSpecs.dual M, V.left) :=
      ((homToSheaf M (unit X)).app (op V.left)).hom
    change (∑ k, topValue (asFunctional s) (restrictTo (leOfHom V.hom) (b.vector k)) •
      φ ((b.coord k).restrict V.hom)) = s
    simp_rw [← φ.map_smul]
    rw [← map_sum, b.dualExpansion]
    exact dualSection_asFunctional s

private def Coordinates.sectionEquiv {M : X.Modules} {U : X.Opens} {n : ℕ}
    (b : Coordinates M U n) (V : Over U) : Γ(M, V.left) ≃ₗ[Γ(X, V.left)] Fin n → Γ(X, V.left) :=
  let fn : Γ(M, V.left) →ₗ[Γ(X, V.left)] Fin n → Γ(X, V.left) :=
    LinearMap.pi (fun k ↦ atOpen (b.coord k) V)
  let vec : (Fin n → Γ(X, V.left)) →ₗ[Γ(X, V.left)] Γ(M, V.left) :=
    ∑ k, (LinearMap.toSpanSingleton _ _ (restrictTo (leOfHom V.hom) (b.vector k))).comp
      (LinearMap.proj k)
  LinearEquiv.ofLinearMap fn vec
    (by
      apply LinearMap.ext
      intro r
      funext k
      change atOpen (b.coord k) V (vec r) = r k
      simp only [vec, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.proj_apply, map_sum, map_smul]
      change (∑ l, r l * value (b.coord k) V
        (restrictTo (leOfHom V.hom) (b.vector l))) = r k
      simp [b.pairing_restrict])
    (by
      apply LinearMap.ext
      intro s
      change vec (fn s) = s
      simp only [vec, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.toSpanSingleton_apply, LinearMap.proj_apply]
      exact b.expansion V s)

private lemma Coordinates.isIso_app_of_vectors {M N : X.Modules} {U : X.Opens} {n : ℕ}
    (b : Coordinates M U n) (c : Coordinates N U n) (g : M ⟶ N)
    (h : ∀ k, g.app U (b.vector k) = c.vector k) (V : Over U) : IsIso (g.app V.left) := by
  let e := (b.sectionEquiv V).trans (c.sectionEquiv V).symm
  have he (s : Γ(M, V.left)) : g.app V.left s = e s := by
    conv_lhs => rw [← b.expansion V s]
    let gV : Γ(M, V.left) ⟶ Γ(N, V.left) := g.app V.left
    refine (map_sum (ConcreteCategory.hom (C := Ab) gV) _ _).trans ?_
    change (∑ k, g.app V.left (value (b.coord k) V s •
      restrictTo (leOfHom V.hom) (b.vector k))) = e s
    simp only [Scheme.Modules.Hom.app_smul]
    have hn (k : Fin n) :
        g.app V.left (restrictTo (leOfHom V.hom) (b.vector k)) =
          restrictTo (leOfHom V.hom) (c.vector k) :=
      (congr($(g.mapPresheaf.naturality V.hom.op) (b.vector k))).trans
        (congrArg (restrictTo (leOfHom V.hom)) (h k))
    simp_rw [hn]
    change _ = (∑ k, (LinearMap.toSpanSingleton _ _
      (restrictTo (leOfHom V.hom) (c.vector k))).comp (LinearMap.proj k))
        (fun k ↦ value (b.coord k) V s)
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.proj_apply]
  exact (ConcreteCategory.isIso_iff_bijective (g.app V.left)).2
    (by
      have hfun : (fun s : Γ(M, V.left) ↦ g.app V.left s) = e := funext he
      change Function.Bijective (fun s : Γ(M, V.left) ↦ g.app V.left s)
      exact hfun.symm ▸ e.bijective)

/-- For a module with local finite frames, the canonical map from the
pullback of its dual to the dual of its pullback is an isomorphism. -/
theorem pullbackDualOfFrame :
    Specs.SchemeFoundations.FiniteFrameDualPullback.PullbackDualOfFrame := by
  intro X Y f M n h
  have : IsIso (dualComparison f M) := by
    apply isIso_of_locally_app
    intro y
    obtain ⟨U, hy, ⟨frame⟩⟩ := h (f y)
    let b := coordinatesOfFrame frame
    refine ⟨f ⁻¹ᵁ U, hy, ?_⟩
    intro V hV
    exact Coordinates.isIso_app_of_vectors (b.dual.pull f) ((b.pull f).dual)
      (dualComparison f M) (fun k ↦ dualComparison_section f (b.coord k)) (within hV)
  exact ⟨(asIso (dualComparison f M)).symm⟩

end

end SchemeFoundations.FiniteFrameDualPullback
