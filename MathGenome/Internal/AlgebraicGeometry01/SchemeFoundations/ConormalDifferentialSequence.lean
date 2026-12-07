import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalDifferentialSequence
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentDifferentials

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.ConormalDifferentialSequence
open PresheafOfModulesOfCommRing (Derivation')

namespace SchemeFoundations.ConormalDifferentialSequence

universe u

noncomputable section

variable {X Y S : Scheme.{u}}

theorem affine_ideal_conditional :
    Specs.SchemeFoundations.ConormalDifferentialSequence.affine_ideal.{u} := by
  intro X Y i hi U
  refine ⟨i.app_surjective U.1 U.2, fun n => ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  change i.ker.ideal U ^ n = _
  rw [i.ker_apply]

theorem affine_right_exact_conditional :
    Specs.SchemeFoundations.ConormalDifferentialSequence.affine_right_exact.{u} := by
  intro X Y S i hi p U V h
  let R := Γ(S, V.1)
  let A := Γ(Y, U.1)
  let B := Γ(X, i ⁻¹ᵁ U.1)
  let φ := p.appLE V.1 U.1 h
  let ψ := i.app U.1
  let : Algebra R A := φ.hom.toAlgebra
  let : Algebra A B := ψ.hom.toAlgebra
  let : Algebra R B := (φ ≫ ψ).hom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  exact ⟨KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange _ _ _
    (i.app_surjective U.1 U.2), KaehlerDifferential.mapBaseChange_surjective _ _ _
    (i.app_surjective U.1 U.2)⟩

set_option backward.isDefEq.respectTransparency false in
private def idealToPullbackPresheaf (i : X ⟶ Y) (p : Y ⟶ S) :
    (kernelPower i 1).toPresheafOfModules ⟶
      ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj (relativeDifferentials p))).val := by
  let M := relativeDifferentials p
  let a := Scheme.Modules.pullbackPushforwardAdjunction i
  let D := (relativeDifferential p).postcomp (a.unit.app M).val
  refine PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom
        ((D.d (X := U)).comp ((kernelPower i 1).obj U).subtype.toAddMonoidHom)
      naturality := ?_ } ?_
  · intro U V f
    ext r
    exact D.d_map f r.1
  · intro U r x
    let r' : Γ(Y, U.unop) := r
    let x' : Γ(Y, U.unop) := x.1
    change D.d (r' * x') =
      i.app U.unop r' • (show Γ((Scheme.Modules.pullback i).obj M, i ⁻¹ᵁ U.unop) from D.d x')
    have hx : i.app U.unop x.1 = 0 := by
      have hx := x.2
      change x.1 ∈ RingHom.ker (i.app U.unop).hom ^ 1 at hx
      change (i.app U.unop).hom x.1 = 0
      apply RingHom.mem_ker.mp
      simpa only [pow_one] using hx
    exact (D.d_mul r' x').trans (by
      change i.app U.unop r' • (show Γ((Scheme.Modules.pullback i).obj M, i ⁻¹ᵁ U.unop) from D.d x') +
        i.app U.unop x' • (show Γ((Scheme.Modules.pullback i).obj M, i ⁻¹ᵁ U.unop) from D.d r') = _
      have hx' : i.app U.unop x' = 0 := hx
      rw [hx', zero_smul, add_zero])

set_option backward.isDefEq.respectTransparency false in
private lemma idealToPullbackPresheaf_apply (i : X ⟶ Y) (p : Y ⟶ S) (U : Y.Opens)
    (x : (kernelPower i 1).toPresheafOfModules.obj (op U)) :
    (idealToPullbackPresheaf i p).app (op U) x =
      pullSection i (relativeDifferentials p) U ((relativeDifferential p).d x.1) := rfl

set_option backward.isDefEq.respectTransparency false in
private lemma idealToPullbackPresheaf_killsSquare (i : X ⟶ Y) (p : Y ⟶ S)
    (k : (kernelPower i 2).toPresheafOfModules ⟶ (kernelPower i 1).toPresheafOfModules)
    (hk : ∀ (U : Y.Opens) (x : (kernelPower i 2).toPresheafOfModules.obj (op U)),
      (k.app (op U) x).1 = x.1) :
    k ≫ idealToPullbackPresheaf i p = 0 := by
  let M := relativeDifferentials p
  let a := Scheme.Modules.pullbackPushforwardAdjunction i
  let D := (relativeDifferential p).postcomp (a.unit.app M).val
  ext U x
  have hx := x.2
  change x.1 ∈ RingHom.ker (i.app U.unop).hom ^ 2 at hx
  change D.d ((k.app U x).1) = 0
  rw [show (k.app U x).1 = x.1 from hk U.unop x]
  let r : Γ(Y, U.unop) := x.1
  change r ∈ RingHom.ker (i.app U.unop).hom ^ 2 at hx
  change D.d r = 0
  rw [pow_two] at hx
  refine Submodule.mul_induction_on (C := fun r : Γ(Y, U.unop) => D.d r = 0) hx
    ?_ (fun a b ha hb => ?_)
  · intro a ha b hb
    rw [D.d_mul]
    change i.app U.unop a • (show Γ((Scheme.Modules.pullback i).obj M, i ⁻¹ᵁ U.unop) from D.d b) +
      i.app U.unop b • (show Γ((Scheme.Modules.pullback i).obj M, i ⁻¹ᵁ U.unop) from D.d a) = _
    have ha' : i.app U.unop a = 0 := ha
    have hb' : i.app U.unop b = 0 := hb
    simp only [ha', hb', zero_smul, zero_add]
  · rw [map_add, ha, hb, add_zero]

set_option backward.isDefEq.respectTransparency false in
private def conormalHomEquiv (i : X ⟶ Y) [IsClosedImmersion i] (N : X.Modules) :
    (conormal i ⟶ N) ≃
      (cotangentPresheaf i ⟶ ((Scheme.Modules.pushforward i).obj N).val) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).trans
    (PresheafOfModules.sheafificationHomEquiv (𝟙 Y.ringCatSheaf.obj))

set_option backward.isDefEq.respectTransparency false in
private lemma conormalHomEquiv_app (i : X ⟶ Y) [IsClosedImmersion i]
    {N : X.Modules} (g : conormal i ⟶ N) (U : Y.Opens)
    (r : RingHom.ker (i.app U).hom) :
    (conormalHomEquiv i N g).app (op U)
        ((cokernel.π _ : (kernelPower i 1).toPresheafOfModules ⟶ cotangentPresheaf i).app (op U)
          ⟨r.1, by
            change r.1 ∈ RingHom.ker (i.app U).hom ^ 1
            simpa only [pow_one] using r.2⟩) =
      g.app (i ⁻¹ᵁ U) (conormalSection i U r) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  let a := Scheme.Modules.pullbackPushforwardAdjunction i
  let j := (cokernel.π _ : (kernelPower i 1).toPresheafOfModules ⟶ cotangentPresheaf i).app
    (op U) ⟨r.1, by
      change r.1 ∈ RingHom.ker (i.app U).hom ^ 1
      simpa only [pow_one] using r.2⟩
  change (adj.homEquiv _ _ (a.homEquiv _ _ g)).app (op U) j = _
  rw [adj.homEquiv_unit, a.homEquiv_unit]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def conormalDifferential (i : X ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ S) :
    conormal i ⟶ (Scheme.Modules.pullback i).obj (relativeDifferentials p) :=
  (conormalHomEquiv i _).symm
    (show cotangentPresheaf i ⟶ _ from
      cokernel.desc _ (idealToPullbackPresheaf i p)
        (idealToPullbackPresheaf_killsSquare i p _ (fun _ _ => rfl)))

set_option backward.isDefEq.respectTransparency false in
private lemma conormalDifferential_section (i : X ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ S)
    (U : Y.Opens) (r : RingHom.ker (i.app U).hom) :
    (conormalDifferential i p).app (i ⁻¹ᵁ U) (conormalSection i U r) =
      pullSection i (relativeDifferentials p) U ((relativeDifferential p).d r.1) := by
  rw [← conormalHomEquiv_app]
  change ((conormalHomEquiv i _) ((conormalHomEquiv i _).symm _)).app _ _ = _
  rw [Equiv.apply_symm_apply]
  let x : (kernelPower i 1).toPresheafOfModules.obj (op U) :=
    ⟨r.1, by
      change r.1 ∈ RingHom.ker (i.app U).hom ^ 1
      simpa only [pow_one] using r.2⟩
  exact (congrArg (fun f : (kernelPower i 1).toPresheafOfModules ⟶ _ => f.app (op U) x)
    (cokernel.π_desc _ _ _)).trans (idealToPullbackPresheaf_apply i p U x)

set_option backward.isDefEq.respectTransparency false in
private lemma conormal_hom_ext (i : X ⟶ Y) [IsClosedImmersion i] {N : X.Modules}
    {f g : conormal i ⟶ N}
    (h : ∀ (U : Y.Opens) (r : RingHom.ker (i.app U).hom),
      f.app (i ⁻¹ᵁ U) (conormalSection i U r) =
        g.app (i ⁻¹ᵁ U) (conormalSection i U r)) : f = g := by
  apply (conormalHomEquiv i _).injective
  apply (cancel_epi (cokernel.π _ : (kernelPower i 1).toPresheafOfModules ⟶ cotangentPresheaf i)).mp
  ext U x
  let r : RingHom.ker (i.app U.unop).hom := ⟨x.1, by
    have hx := x.2
    change x.1 ∈ RingHom.ker (i.app U.unop).hom ^ 1 at hx
    simpa only [pow_one] using hx⟩
  exact (conormalHomEquiv_app i f U.unop r).trans
    ((h U.unop r).trans (conormalHomEquiv_app i g U.unop r).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma baseApp_d_zero (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (h : U ≤ f ⁻¹ᵁ V) (a : Γ(S, V)) :
    (relativeDifferential f).d (f.appLE V U h a) = 0 := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.base
  let c : S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf := ⟨f.c⟩
  let e := adj.unit.app S.sheaf
  have he := adj.homEquiv_unit _ _ ((adj.homEquiv _ _).symm c)
  rw [Equiv.apply_symm_apply] at he
  have heV := congrArg
    (fun g : S.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj X.sheaf =>
      g.hom.app (op V) a) he
  change f.app V a =
    (relativeStructureMap f).app (op (f ⁻¹ᵁ V)) (e.hom.app (op V) a) at heV
  change (relativeDifferential f).d (X.presheaf.map (homOfLE h).op (f.app V a)) = 0
  refine ((relativeDifferential f).d_map (homOfLE h).op (f.app V a)).trans ?_
  have hz := (congrArg (fun b : Γ(X, f ⁻¹ᵁ V) => (relativeDifferential f).d b) heV).trans
    (PresheafOfModulesOfCommRing.Derivation'.d_app (relativeDifferential f) (e.hom.app (op V) a))
  exact (congrArg (fun m => (relativeDifferentials f).val.map (homOfLE h).op m) hz).trans
    (map_zero _)

open TopCat
open Topology

private abbrev affineOverBasis (p : Y ⟶ S) :=
  { U : Y.Opens // IsAffineOpen U ∧ ∃ V : S.affineOpens, U ≤ p ⁻¹ᵁ V.1 }

private def affineOverInclusion (p : Y ⟶ S) : affineOverBasis p ⥤ Y.Opens where
  obj U := U.1
  map f := homOfLE f.le

private lemma affineOver_isBasis (p : Y ⟶ S) :
    Opens.IsBasis (Set.range (affineOverInclusion p).obj) := by
  rw [Opens.isBasis_iff_nbhd]
  intro W y hy
  obtain ⟨V, hV, hyV, _⟩ :=
    Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (show p y ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨U, hU, hyU, hUW⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ W ⊓ p ⁻¹ᵁ V from ⟨hy, hyV⟩)
  exact ⟨U, ⟨⟨U, hU, ⟨⟨V, hV⟩, hUW.trans inf_le_right⟩⟩, rfl⟩, hyU,
    hUW.trans inf_le_left⟩

/-- Pulling ambient affine opens back to the closed subscheme supplies the basis for descent. -/
private def closedAffineBasis (i : X ⟶ Y) (p : Y ⟶ S) :
    affineOverBasis p ⥤ X.Opens :=
  affineOverInclusion p ⋙ Opens.map i.base

private lemma closedAffine_isBasis (i : X ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ S) :
    Opens.IsBasis (Set.range (closedAffineBasis i p).obj) := by
  convert (affineOver_isBasis p).of_isInducing i.isClosedEmbedding.isEmbedding.isInducing using 1
  ext W
  constructor
  · rintro ⟨U, rfl⟩
    exact ⟨U.1, ⟨U, rfl⟩, rfl⟩
  · rintro ⟨U, ⟨V, rfl⟩, rfl⟩
    exact ⟨V, rfl⟩

private instance (i : X ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ S) :
    (closedAffineBasis i p).IsLocallyFull (Opens.grothendieckTopology (X : TopCat)) where
  functorPushforward_imageSieve_mem := by
    intro U V f x hx
    obtain ⟨_, ⟨W, rfl⟩, hxW, hW⟩ := Opens.isBasis_iff_nbhd.mp (affineOver_isBasis p)
      (show i x ∈ (affineOverInclusion p).obj U ⊓ (affineOverInclusion p).obj V from
        ⟨hx, f.le hx⟩)
    let a : W ⟶ U := homOfLE (hW.trans inf_le_left)
    let b : W ⟶ V := homOfLE (hW.trans inf_le_right)
    exact ⟨(closedAffineBasis i p).obj W, (closedAffineBasis i p).map a,
      ⟨W, a, 𝟙 _, ⟨b, Subsingleton.elim _ _⟩, by simp⟩, hxW⟩

section Basis

variable {C : Type u} [Category C] (G : C ⥤ X.Opens)
  [G.IsCoverDense (Opens.grothendieckTopology (X : TopCat))]

set_option backward.isDefEq.respectTransparency false in
private lemma section_eq_of_basis {N : X.Modules} {U : X.Opens} {s t : Γ(N, U)}
    (h : ∀ (c : C) (f : G.obj c ⟶ U), N.presheaf.map f.op s = N.presheaf.map f.op t) :
    s = t := by
  let F : TopCat.Sheaf (Type u) (X : TopCat) :=
    (sheafCompose _ (forget AddCommGrpCat.{u})).obj ((SheafOfModules.toSheaf X.ringCatSheaf).obj N)
  exact Functor.IsCoverDense.ext G F U (s := s) (t := t) (fun c f => h c f)

variable [G.IsLocallyFull (Opens.grothendieckTopology (X : TopCat))]
  {M N : X.Modules}

set_option backward.isDefEq.respectTransparency false in
private lemma module_hom_ext_of_basis {f g : M ⟶ N}
    (h : ∀ c, f.app (G.obj c) = g.app (G.obj c)) : f = g := by
  let e := Functor.IsCoverDense.restrictHomEquivHom
    (G := G) (ℱ := M.presheaf) (ℱ' := (SheafOfModules.toSheaf _).obj N)
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply e.symm.injective
  ext c x
  exact congrArg (fun k : Γ(M, G.obj c.unop) ⟶ _ => k x) (h c.unop)

variable (k : ∀ c, Γ(M, G.obj c) →ₗ[Γ(X, G.obj c)] Γ(N, G.obj c))
  (hk : ∀ ⦃c d⦄ (f : c ⟶ d) (m : Γ(M, G.obj d)),
    N.presheaf.map (G.map f).op (k d m) =
      k c (M.presheaf.map (G.map f).op m))

set_option backward.isDefEq.respectTransparency false in
private def basisAddHom : M.presheaf ⟶ N.presheaf :=
  Functor.IsCoverDense.restrictHomEquivHom
    (G := G) (ℱ := M.presheaf) (ℱ' := (SheafOfModules.toSheaf _).obj N)
    { app := fun c => AddCommGrpCat.ofHom (k c.unop).toAddMonoidHom
      naturality := fun _ _ f => by
        ext m
        exact (hk f.unop m).symm }

set_option backward.isDefEq.respectTransparency false in
private lemma basisAddHom_app (c : C) (m : Γ(M, G.obj c)) :
    (basisAddHom G k hk).app (op (G.obj c)) m = k c m := by
  let e := Functor.IsCoverDense.restrictHomEquivHom
    (G := G) (ℱ := M.presheaf) (ℱ' := (SheafOfModules.toSheaf _).obj N)
  have he := e.left_inv
    { app := fun c => AddCommGrpCat.ofHom (k c.unop).toAddMonoidHom
      naturality := fun _ _ f => by
        ext m
        exact (hk f.unop m).symm }
  exact congrArg (fun f : G.op ⋙ M.presheaf ⟶ G.op ⋙ N.presheaf => f.app (op c) m) he

set_option backward.isDefEq.respectTransparency false in
private def moduleHomFromBasis : M ⟶ N := by
  refine ⟨PresheafOfModules.homMk (basisAddHom G k hk) ?_⟩
  intro U r m
  let r' : Γ(X, U.unop) := r
  apply section_eq_of_basis G (N := N)
  intro c f
  change N.presheaf.map f.op ((basisAddHom G k hk).app U (r' • m)) =
    N.presheaf.map f.op (r' • (show Γ(N, U.unop) from (basisAddHom G k hk).app U m))
  have hn (x : Γ(M, U.unop)) :
      N.presheaf.map f.op ((basisAddHom G k hk).app U x) =
        k c (M.presheaf.map f.op x) :=
    (congrArg (fun h : Γ(M, U.unop) ⟶ _ => h x)
      ((basisAddHom G k hk).naturality f.op).symm).trans (basisAddHom_app G k hk c _)
  rw [hn, N.map_smul, hn, M.map_smul, map_smul]

set_option backward.isDefEq.respectTransparency false in
private lemma moduleHomFromBasis_app (c : C) (m : Γ(M, G.obj c)) :
    (moduleHomFromBasis G k hk).app (G.obj c) m = k c m :=
  basisAddHom_app G k hk c m

end Basis

open Specs.SchemeFoundations.QuasiCoherentDifferentials

set_option backward.isDefEq.respectTransparency false in
private lemma affine_d_ext {f : X ⟶ S} {U : X.Opens} {V : S.Opens} {h : U ≤ f ⁻¹ᵁ V}
    {e : CommRingCat.KaehlerDifferential (f.appLE V U h) ≅ (relativeDifferentials f).val.obj (op U)}
    (he : AffineSectionsComparison f U V h e) {N : ModuleCat.{u} Γ(X, U)}
    {a b : (relativeDifferentials f).val.obj (op U) ⟶ N}
    (hab : ∀ r : Γ(X, U), a ((relativeDifferential f).d r) = b ((relativeDifferential f).d r)) :
    a = b := by
  apply (cancel_epi e.hom).mp
  apply CommRingCat.KaehlerDifferential.ext
  intro r
  change a (e.hom (CommRingCat.KaehlerDifferential.d r)) =
    b (e.hom (CommRingCat.KaehlerDifferential.d r))
  exact (congrArg a (he r)).trans ((hab r).trans (congrArg b (he r)).symm)

section DifferentialBasis

variable {C : Type u} [Category C] (G : C ⥤ X.Opens)
  [G.IsCoverDense (Opens.grothendieckTopology (X : TopCat))]
  [G.IsLocallyFull (Opens.grothendieckTopology (X : TopCat))]

set_option backward.isDefEq.respectTransparency false in
private lemma differential_hom_ext (hasAffine : affine_sections.{u})
    (f : X ⟶ S) (V : C → S.affineOpens) (hU : ∀ c, IsAffineOpen (G.obj c))
    (h : ∀ c, G.obj c ≤ f ⁻¹ᵁ (V c).1)
    {N : X.Modules} {a b : relativeDifferentials f ⟶ N}
    (hab : ∀ (c : C) (r : Γ(X, G.obj c)),
      a.app (G.obj c) ((relativeDifferential f).d r) =
        b.app (G.obj c) ((relativeDifferential f).d r)) :
    a = b := by
  apply module_hom_ext_of_basis G
  intro c
  obtain ⟨e, he⟩ := hasAffine f (G.obj c) (V c).1 (hU c) (V c).2 (h c)
  have hh : a.val.app (op (G.obj c)) = b.val.app (op (G.obj c)) :=
    affine_d_ext he (hab c)
  exact congrArg (fun g => (forget₂ (ModuleCat Γ(X, G.obj c)) AddCommGrpCat).map g) hh

set_option backward.isDefEq.respectTransparency false in
private lemma differential_hom_of_basis (hasAffine : affine_sections.{u})
    (f : X ⟶ S) (V : C → S.affineOpens) (hU : ∀ c, IsAffineOpen (G.obj c))
    (h : ∀ c, G.obj c ≤ f ⁻¹ᵁ (V c).1)
    {N : X.Modules}
    (D : ∀ c, (N.val.obj (op (G.obj c))).Derivation (f.appLE (V c).1 (G.obj c) (h c)))
    (hD : ∀ ⦃c d⦄ (g : c ⟶ d) (r : Γ(X, G.obj d)),
      N.presheaf.map (G.map g).op ((D d).d r) =
        (D c).d (X.presheaf.map (G.map g).op r)) :
    ∃ a : relativeDifferentials f ⟶ N, ∀ (c : C) (r : Γ(X, G.obj c)),
      a.app (G.obj c) ((relativeDifferential f).d r) = (D c).d r := by
  choose e he using fun c => hasAffine f (G.obj c) (V c).1 (hU c) (V c).2 (h c)
  let k (c : C) : (relativeDifferentials f).val.obj (op (G.obj c)) ⟶ N.val.obj (op (G.obj c)) :=
    (e c).inv ≫ (D c).desc
  have hk (c : C) (r : Γ(X, G.obj c)) :
      k c ((relativeDifferential f).d r) = (D c).d r := by
    rw [← he c r]
    exact (congrArg (fun m => (D c).desc m) (ModuleCat.inv_hom_apply (e c) _)).trans
      ((D c).desc_d r)
  have hkn ⦃c d : C⦄ (g : c ⟶ d) (m : Γ(relativeDifferentials f, G.obj d)) :
      N.presheaf.map (G.map g).op (k d m) = k c ((relativeDifferentials f).presheaf.map (G.map g).op m) := by
    let gg := (G.map g).op
    let F := ModuleCat.restrictScalars (X.presheaf.map gg).hom
    let a : (relativeDifferentials f).val.obj (op (G.obj d)) ⟶ F.obj (N.val.obj (op (G.obj c))) :=
      k d ≫ N.val.map gg
    let b : (relativeDifferentials f).val.obj (op (G.obj d)) ⟶ F.obj (N.val.obj (op (G.obj c))) :=
      (relativeDifferentials f).val.map gg ≫ F.map (k c)
    have hab : a = b := by
      apply affine_d_ext (he d)
      intro r
      change N.presheaf.map gg (k d ((relativeDifferential f).d r)) =
        k c ((relativeDifferentials f).presheaf.map gg ((relativeDifferential f).d r))
      rw [hk]
      have hd := (relativeDifferential f).d_map gg r
      exact (hD g r).trans ((hk c _).symm.trans (congrArg (k c) hd))
    exact congrArg (fun v => v m) hab
  refine ⟨moduleHomFromBasis G (fun c => (k c).hom) hkn, fun c r => ?_⟩
  exact (moduleHomFromBasis_app G _ hkn c _).trans (hk c r)

end DifferentialBasis

private noncomputable def chartBase (p : Y ⟶ S) (U : affineOverBasis p) : S.affineOpens :=
  U.2.2.choose

private lemma chart_le (p : Y ⟶ S) (U : affineOverBasis p) :
    U.1 ≤ p ⁻¹ᵁ (chartBase p U).1 :=
  U.2.2.choose_spec

private instance (p : Y ⟶ S) :
    (affineOverInclusion p).IsCoverDense (Opens.grothendieckTopology (Y : TopCat)) :=
  (TopCat.Opens.coverDense_iff_isBasis _).mpr (affineOver_isBasis p)

private instance (p : Y ⟶ S) : (affineOverInclusion p).Full where
  map_surjective := fun f => ⟨homOfLE f.le, Subsingleton.elim _ _⟩

private instance (i : X ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ S) :
    (closedAffineBasis i p).IsCoverDense (Opens.grothendieckTopology (X : TopCat)) :=
  (TopCat.Opens.coverDense_iff_isBasis _).mpr (closedAffine_isBasis i p)

private lemma closedChart_le (i : X ⟶ Y) (p : Y ⟶ S) (U : affineOverBasis p) :
    i ⁻¹ᵁ U.1 ≤ (i ≫ p) ⁻¹ᵁ (chartBase p U).1 :=
  fun _ hx => chart_le p U hx

private lemma closedChart_appLE (i : X ⟶ Y) (p : Y ⟶ S) (U : affineOverBasis p) :
    p.appLE (chartBase p U).1 U.1 (chart_le p U) ≫ i.app U.1 =
      (i ≫ p).appLE (chartBase p U).1 (i ⁻¹ᵁ U.1) (closedChart_le i p U) := by
  rw [i.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]

set_option backward.isDefEq.respectTransparency false in
private lemma adjoint_app (i : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (g : (Scheme.Modules.pullback i).obj M ⟶ N) (U : Y.Opens) (m : Γ(M, U)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ g).app U m =
      g.app (i ⁻¹ᵁ U) (pullSection i M U m) := by
  rw [Adjunction.homEquiv_unit]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma app_restrict (i : X ⟶ Y) {U V : Y.Opens} (g : U ⟶ V) (r : Γ(Y, V)) :
    i.app U (Y.presheaf.map g.op r) =
      X.presheaf.map ((Opens.map i.base).map g).op (i.app V r) :=
  congrArg (fun f : Γ(Y, V) ⟶ Γ(X, i ⁻¹ᵁ U) => f r) (i.naturality g.op)

set_option backward.isDefEq.respectTransparency false in
private lemma exists_pullbackDifferential (hasAffine : affine_sections.{u}) (i : X ⟶ Y)
    (p : Y ⟶ S) :
    ∃ β : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶ relativeDifferentials (i ≫ p),
      ∀ (U : Y.Opens) (b : Γ(Y, U)),
        β.app (i ⁻¹ᵁ U)
            (pullSection i (relativeDifferentials p) U ((relativeDifferential p).d b)) =
          (relativeDifferential (i ≫ p)).d (i.app U b) := by
  let f := i ≫ p
  let N := (Scheme.Modules.pushforward i).obj (relativeDifferentials f)
  let D (U : affineOverBasis p) :
      (N.val.obj (op U.1)).Derivation (p.appLE (chartBase p U).1 U.1 (chart_le p U)) :=
    ModuleCat.Derivation.mk (fun b => (relativeDifferential f).d (i.app U.1 b))
      (fun b b' => by simp only [map_add])
      (fun b b' => by
        simp only [map_mul]
        exact (relativeDifferential f).d_mul _ _)
      (fun a => by
        have hh := congrArg (fun z : Γ(S, (chartBase p U).1) ⟶ Γ(X, i ⁻¹ᵁ U.1) => z a)
          (closedChart_appLE i p U)
        exact (congrArg (fun b : Γ(X, i ⁻¹ᵁ U.1) => (relativeDifferential f).d b) hh).trans
          (baseApp_d_zero f _ _ (closedChart_le i p U) a))
  obtain ⟨g, hg⟩ := differential_hom_of_basis (affineOverInclusion p) hasAffine p
    (chartBase p) (fun U => U.2.1) (chart_le p) D (by
      intro U V k r
      change (relativeDifferentials f).val.map ((Opens.map i.base).map (homOfLE k.le)).op
        ((relativeDifferential f).d (i.app V.1 r)) =
        (relativeDifferential f).d (i.app U.1 (Y.presheaf.map (homOfLE k.le).op r))
      exact ((relativeDifferential f).d_map _ _).symm.trans
        (congrArg (fun b : Γ(X, i ⁻¹ᵁ U.1) => (relativeDifferential f).d b)
          (app_restrict i (homOfLE k.le) r)).symm)
  let a := Scheme.Modules.pullbackPushforwardAdjunction i
  refine ⟨(a.homEquiv _ _).symm g, fun U b => ?_⟩
  rw [← adjoint_app, Equiv.apply_symm_apply]
  apply section_eq_of_basis (affineOverInclusion p) (N := N)
  intro V k
  have hn := congrArg (fun z : Γ(relativeDifferentials p, U) ⟶ Γ(N, V.1) =>
      z ((relativeDifferential p).d b)) (g.mapPresheaf.naturality k.op).symm
  exact hn.trans ((congrArg (g.app V.1) ((relativeDifferential p).d_map k.op b).symm).trans
    ((hg V (Y.presheaf.map k.op b)).trans
      ((congrArg (fun z : Γ(X, i ⁻¹ᵁ V.1) => (relativeDifferential f).d z)
          (app_restrict i k b)).trans ((relativeDifferential f).d_map _ _))))

set_option backward.isDefEq.respectTransparency false in
private lemma descend_derivation {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    (hs : Function.Surjective ψ) {N : ModuleCat.{u} B}
    (D : ((ModuleCat.restrictScalars ψ.hom).obj N).Derivation φ)
    (hz : ∀ a : A, ψ a = 0 → D.d a = 0) :
    ∃ E : N.Derivation (φ ≫ ψ), ∀ a : A, E.d (ψ a) = D.d a := by
  have hEq (a b : A) (h : ψ a = ψ b) : D.d a = D.d b := by
    have hh : ψ (a - b) = 0 := by rw [map_sub, h, sub_self]
    have hD := hz (a - b) hh
    have hh' := D.d_add (a - b) b
    rw [sub_add_cancel, hD, zero_add] at hh'
    exact hh'
  let v (b : B) : N := D.d ((hs b).choose)
  have hv (a : A) : v (ψ a) = D.d a := hEq _ _ (hs (ψ a)).choose_spec
  refine ⟨ModuleCat.Derivation.mk v ?_ ?_ ?_, hv⟩
  · intro b b'
    obtain ⟨a, rfl⟩ := hs b
    obtain ⟨a', rfl⟩ := hs b'
    rw [← map_add, hv, hv, hv]
    exact D.d_add _ _
  · intro b b'
    obtain ⟨a, rfl⟩ := hs b
    obtain ⟨a', rfl⟩ := hs b'
    rw [← map_mul, hv, hv, hv]
    exact D.d_mul _ _
  · intro r
    change v (ψ (φ r)) = 0
    exact (hv (φ r)).trans (D.d_map r)

set_option backward.isDefEq.respectTransparency false in
private lemma pullback_differential_ext (hasAffine : affine_sections.{u}) (i : X ⟶ Y)
    (p : Y ⟶ S) {N : X.Modules}
    {a b : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶ N}
    (hab : ∀ (U : affineOverBasis p) (r : Γ(Y, U.1)),
      a.app (i ⁻¹ᵁ U.1) (pullSection i (relativeDifferentials p) U.1 ((relativeDifferential p).d r)) =
        b.app (i ⁻¹ᵁ U.1) (pullSection i (relativeDifferentials p) U.1 ((relativeDifferential p).d r))) :
    a = b := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _).injective
  apply differential_hom_ext (affineOverInclusion p) hasAffine p (chartBase p)
    (fun U => U.2.1) (chart_le p)
  intro U r
  exact (adjoint_app i a U.1 _).trans ((hab U r).trans (adjoint_app i b U.1 _).symm)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A map killing the conormal term descends by factoring its derivation on every affine chart. -/
private lemma exists_desc_of_kills_conormal
    (hasAffine : affine_sections.{u}) (i : X ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ S)
    (β : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶ relativeDifferentials (i ≫ p))
    (hβ : ∀ (U : Y.Opens) (b : Γ(Y, U)),
      β.app (i ⁻¹ᵁ U)
          (pullSection i (relativeDifferentials p) U ((relativeDifferential p).d b)) =
        (relativeDifferential (i ≫ p)).d (i.app U b))
    {N : X.Modules}
    (γ : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶ N)
    (hγ : conormalDifferential i p ≫ γ = 0) :
    ∃! δ : relativeDifferentials (i ≫ p) ⟶ N, β ≫ δ = γ := by
  let f := i ≫ p
  let ψ := fun U : affineOverBasis p => i.app U.1
  let φ := fun U : affineOverBasis p => p.appLE (chartBase p U).1 U.1 (chart_le p U)
  let g := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ γ
  let D := (relativeDifferential p).postcomp g.val
  let D' (U : affineOverBasis p) :
      ((ModuleCat.restrictScalars (ψ U).hom).obj (N.val.obj (op (i ⁻¹ᵁ U.1)))).Derivation (φ U) :=
    ModuleCat.Derivation.mk (fun b => D.d b)
      (fun a b => map_add D.d a b) (fun a b => D.d_mul a b)
      (fun a => by
        change g.app U.1 ((relativeDifferential p).d (φ U a)) = 0
        exact (congrArg (g.app U.1) (baseApp_d_zero p U.1 (chartBase p U).1 (chart_le p U) a)).trans
          (map_zero _))
  have hz (U : affineOverBasis p) (r : Γ(Y, U.1)) (hr : ψ U r = 0) : (D' U).d r = 0 := by
    let rI : RingHom.ker (i.app U.1).hom := ⟨r, hr⟩
    change g.app U.1 ((relativeDifferential p).d r) = 0
    rw [adjoint_app, ← conormalDifferential_section i p U.1 rI]
    exact congrArg (fun a : conormal i ⟶ N => a.app (i ⁻¹ᵁ U.1) (conormalSection i U.1 rI)) hγ
  have hsur (U : affineOverBasis p) : Function.Surjective (ψ U) := i.app_surjective U.1 U.2.1
  have hE (U : affineOverBasis p) :
      ∃ E : (N.val.obj (op (i ⁻¹ᵁ U.1))).Derivation
        (f.appLE (chartBase p U).1 (i ⁻¹ᵁ U.1) (closedChart_le i p U)),
        ∀ r : Γ(Y, U.1), E.d (ψ U r) = D.d r := by
    rw [← closedChart_appLE i p U]
    exact descend_derivation (φ U) (ψ U) (hsur U) (D' U) (hz U)
  choose E hE using hE
  let G := closedAffineBasis i p
  have hAff (U : affineOverBasis p) : IsAffineOpen (G.obj U) := U.2.1.preimage i
  have hEn ⦃U V : affineOverBasis p⦄ (k : U ⟶ V) (r : Γ(X, G.obj V)) :
      N.presheaf.map (G.map k).op ((E V).d r) = (E U).d (X.presheaf.map (G.map k).op r) := by
    obtain ⟨b, rfl⟩ := hsur V r
    let kk : U.1 ⟶ V.1 := homOfLE k.le
    let j : i ⁻¹ᵁ U.1 ⟶ i ⁻¹ᵁ V.1 := (Opens.map i.base).map kk
    change N.presheaf.map j.op ((E V).d (ψ V b)) =
      (E U).d (X.presheaf.map j.op (ψ V b))
    have hres : ψ U (Y.presheaf.map kk.op b) = X.presheaf.map j.op (ψ V b) :=
      app_restrict i kk b
    have hDn : D.d (Y.presheaf.map kk.op b) = N.presheaf.map j.op (D.d b) :=
      D.d_map kk.op b
    calc
      _ = N.presheaf.map j.op (D.d b) :=
        congrArg (fun m : Γ(N, i ⁻¹ᵁ V.1) => N.presheaf.map j.op m) (hE V b)
      _ = D.d (Y.presheaf.map kk.op b) := hDn.symm
      _ = (E U).d (ψ U (Y.presheaf.map kk.op b)) := (hE U (Y.presheaf.map kk.op b)).symm
      _ = _ := congrArg ((E U).d) hres
  obtain ⟨δ, hδ⟩ := differential_hom_of_basis G hasAffine f (chartBase p) hAff
    (closedChart_le i p) E @hEn
  refine ⟨δ, ?_, ?_⟩
  · apply pullback_differential_ext hasAffine i p
    intro U r
    change δ.app (G.obj U) (β.app (G.obj U)
      (pullSection i (relativeDifferentials p) U.1 ((relativeDifferential p).d r))) =
        γ.app (G.obj U)
          (pullSection i (relativeDifferentials p) U.1 ((relativeDifferential p).d r))
    exact (congrArg (δ.app (G.obj U)) (hβ U.1 r)).trans
      ((hδ U (ψ U r)).trans ((hE U r).trans (adjoint_app i γ U.1 _)))
  · intro δ' hδ'
    apply differential_hom_ext G hasAffine f (chartBase p) hAff (closedChart_le i p)
    intro U r
    obtain ⟨b, rfl⟩ := hsur U r
    exact (congrArg (δ'.app (G.obj U)) (hβ U.1 b).symm).trans
      ((congrArg (fun a => a.app (G.obj U)
        (pullSection i (relativeDifferentials p) U.1 ((relativeDifferential p).d b))) hδ').trans
        ((adjoint_app i γ U.1 _).symm.trans ((hE U b).symm.trans (hδ U (ψ U b)).symm)))

set_option backward.isDefEq.respectTransparency false in
theorem right_exact_conditional
    (hasAffine : Specs.SchemeFoundations.QuasiCoherentDifferentials.affine_sections.{u}) :
    Specs.SchemeFoundations.ConormalDifferentialSequence.right_exact.{u} := by
  intro X Y S i hi p
  obtain ⟨β, hβ⟩ := exists_pullbackDifferential hasAffine i p
  let α := conormalDifferential i p
  have w : α ≫ β = 0 := by
    apply conormal_hom_ext i
    intro U r
    change β.app (i ⁻¹ᵁ U) (α.app (i ⁻¹ᵁ U) (conormalSection i U r)) = 0
    have hr : i.app U r.1 = 0 := r.2
    exact (congrArg (β.app (i ⁻¹ᵁ U)) (conormalDifferential_section i p U r)).trans
      ((hβ U r.1).trans ((congrArg (fun b : Γ(X, i ⁻¹ᵁ U) =>
        (relativeDifferential (i ≫ p)).d b) hr).trans (map_zero _)))
  let desc {N : X.Modules} (γ : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶ N)
      (hγ : α ≫ γ = 0) :=
    (exists_desc_of_kills_conormal hasAffine i p β hβ γ hγ).choose
  have desc_spec {N : X.Modules} (γ : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶ N)
      (hγ : α ≫ γ = 0) :=
    (exists_desc_of_kills_conormal hasAffine i p β hβ γ hγ).choose_spec
  let hc := CokernelCofork.IsColimit.ofπ β w @desc
    (fun γ hγ => (desc_spec γ hγ).1)
    (fun γ hγ δ hδ => (desc_spec γ hγ).2 δ hδ)
  refine ⟨α, β, w, (ShortComplex.mk α β w).exact_of_g_is_cokernel hc,
    epi_of_isColimit_cofork hc, conormalDifferential_section i p, hβ⟩

end

end SchemeFoundations.ConormalDifferentialSequence

universe v8_closure_395f2f1362a1fef7_u0
theorem _root_.«SchemeFoundations».«ConormalDifferentialSequence».«affine_ideal» : _root_.«Specs».«SchemeFoundations».«ConormalDifferentialSequence».«affine_ideal».{v8_closure_395f2f1362a1fef7_u0} :=
  @_root_.«SchemeFoundations».«ConormalDifferentialSequence».«affine_ideal_conditional».{v8_closure_395f2f1362a1fef7_u0}
theorem _root_.«SchemeFoundations».«ConormalDifferentialSequence».«affine_right_exact» : _root_.«Specs».«SchemeFoundations».«ConormalDifferentialSequence».«affine_right_exact».{v8_closure_395f2f1362a1fef7_u0} :=
  @_root_.«SchemeFoundations».«ConormalDifferentialSequence».«affine_right_exact_conditional».{v8_closure_395f2f1362a1fef7_u0}
theorem _root_.«SchemeFoundations».«ConormalDifferentialSequence».«right_exact» : _root_.«Specs».«SchemeFoundations».«ConormalDifferentialSequence».«right_exact».{v8_closure_395f2f1362a1fef7_u0} :=
  @_root_.«SchemeFoundations».«ConormalDifferentialSequence».«right_exact_conditional».{v8_closure_395f2f1362a1fef7_u0} (@_root_.«SchemeFoundations».«QuasiCoherentDifferentials».«affine_sections».{v8_closure_395f2f1362a1fef7_u0})
