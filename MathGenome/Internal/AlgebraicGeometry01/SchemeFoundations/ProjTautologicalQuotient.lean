import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTautologicalQuotient
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesImageIdealTwisting
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Batteries.Tactic.OpenPrivate

/-! Construction of the degree-one quotient on relative Proj. -/

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Opposite TopCat Topology
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RelativeProj (QCGradedAlgebra Gluing relativeProj)
open Specs.SchemeFoundations.ProjTwistingLine
  (X LocalDegreeOne GeneratedInDegreeOne TwistingData twisting pullbackOpen
    standardOpen standardOpen_le ratio mulFrame chartRatio restrictModule)
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)
open Specs.SchemeFoundations.ProjAffineBaseChange (chartAlgebra)
open Specs.SchemeFoundations.ProjTautologicalQuotient (TautologicalDegreeOneQuotientStatement)
open Specs.SchemeFoundations.ReesImageIdealTwisting (standardOpenRingIso)
open SchemeFoundations.ReesImageIdealTwisting (standardOpenRingIso_ratio standardOpenRingIso_scalar)

namespace SchemeFoundations.ProjTautologicalQuotient

universe u

section AffineBasis

variable (S : Scheme.{u})

private abbrev affineOpenInclusion : S.affineOpens ⥤ S.Opens where
  obj U := U.1
  map i := homOfLE i.le

private instance : (affineOpenInclusion S).Full where
  map_surjective i := ⟨homOfLE (show _ ≤ _ from i.le), Subsingleton.elim _ _⟩

private instance : (affineOpenInclusion S).IsCoverDense (Opens.grothendieckTopology (S : TopCat)) := by
  apply (TopCat.Opens.coverDense_iff_isBasis _).mpr
  have he : Set.range (affineOpenInclusion S).obj = S.affineOpens := Subtype.range_val
  rw [he]
  exact S.isBasis_affineOpens

variable {S} {M N : S.Modules}
  (k : ∀ U : S.affineOpens, Γ(M, U.1) →ₗ[Γ(S, U.1)] Γ(N, U.1))
  (hk : ∀ ⦃U V : S.affineOpens⦄ (h : V ≤ U) (m : Γ(M, U.1)),
    restrictModule h (k U m) = k V (restrictModule h m))

set_option backward.isDefEq.respectTransparency false in
private def affineAdditiveHom : M.presheaf ⟶ N.presheaf :=
  Functor.IsCoverDense.restrictHomEquivHom
    (G := affineOpenInclusion S) (ℱ := M.presheaf)
    (ℱ' := (SheafOfModules.toSheaf S.ringCatSheaf).obj N)
    { app := fun U => AddCommGrpCat.ofHom (k U.unop).toAddMonoidHom
      naturality := fun _ _ i => by
        ext m
        exact (hk i.unop.le m).symm }

set_option backward.isDefEq.respectTransparency false in
private theorem affineAdditiveHom_app (U : S.affineOpens) (m : Γ(M, U.1)) :
    (affineAdditiveHom k hk).app (op U.1) m = k U m := by
  let e := Functor.IsCoverDense.restrictHomEquivHom
    (G := affineOpenInclusion S) (ℱ := M.presheaf)
    (ℱ' := (SheafOfModules.toSheaf S.ringCatSheaf).obj N)
  have he := e.left_inv
    { app := fun V => AddCommGrpCat.ofHom (k V.unop).toAddMonoidHom
      naturality := fun _ _ i => by
        ext x
        exact (hk i.unop.le x).symm }
  exact congrArg (fun f : (affineOpenInclusion S).op ⋙ M.presheaf ⟶
    (affineOpenInclusion S).op ⋙ N.presheaf => f.app (op U) m) he

set_option backward.isDefEq.respectTransparency false in
/-- Linear maps on the affine basis that commute with restriction extend to a module morphism. -/
def moduleHomFromAffine : M ⟶ N := by
  refine ⟨PresheafOfModules.homMk (affineAdditiveHom k hk) ?_⟩
  intro W r m
  let F : TopCat.Sheaf (Type u) (S : TopCat) :=
    (sheafCompose _ (forget AddCommGrpCat.{u})).obj ((SheafOfModules.toSheaf S.ringCatSheaf).obj N)
  let r' : Γ(S, W.unop) := r
  change (affineAdditiveHom k hk).app W (r' • m) =
    r' • (show Γ(N, W.unop) from (affineAdditiveHom k hk).app W m)
  apply Functor.IsCoverDense.ext (affineOpenInclusion S) F W.unop
  intro U i
  have hn (x : Γ(M, W.unop)) :
      N.presheaf.map i.op ((affineAdditiveHom k hk).app W x) =
        k U (M.presheaf.map i.op x) :=
    ((affineAdditiveHom k hk).naturality_apply i.op x).symm.trans
      (affineAdditiveHom_app k hk U _)
  change N.presheaf.map i.op ((affineAdditiveHom k hk).app W (r' • m)) =
    N.presheaf.map i.op (r' • (show Γ(N, W.unop) from (affineAdditiveHom k hk).app W m))
  rw [hn, N.map_smul, hn, M.map_smul, map_smul]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem moduleHomFromAffine_app (U : S.affineOpens) (m : Γ(M, U.1)) :
    (moduleHomFromAffine k hk).app U.1 m = k U m :=
  affineAdditiveHom_app k hk U m

end AffineBasis

section Fractions

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
  (D : ℕ → Submodule R B) [GradedAlgebra D] {f : B} (hf : f ∈ D 1)

private theorem mulFrame_ratio (g : D 1) :
    mulFrame D f (ratio D hf g.property) = algebraMap B (Localization.Away f) (g : B) := by
  obtain ⟨e, he, hg⟩ := SchemeFoundations.ProjTwistingLine.degreeOneFrame D hf
  exact (he _).symm.trans (hg g.property)

private theorem chartScalar_val (r : R) :
    (algebraMap R (Away D f) r).val =
      algebraMap B (Localization.Away f) (algebraMap R B r) := rfl

open private mulFrame_injective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

/-- With denominator fixed, the degree-one fraction is linear in the numerator. -/
def degreeOneRatioLinear : D 1 →ₗ[R] Away D f where
  toFun g := ratio D hf g.property
  map_add' g h := by
    apply mulFrame_injective D f
    rw [map_add, mulFrame_ratio D hf (g + h), mulFrame_ratio D hf g, mulFrame_ratio D hf h]
    exact map_add (algebraMap B (Localization.Away f)) (g : B) (h : B)
  map_smul' r g := by
    apply mulFrame_injective D f
    rw [RingHom.id_apply, Algebra.smul_def r (ratio D hf g.property)]
    change mulFrame D f (ratio D hf (r • g).property) =
      mulFrame D f ((algebraMap R (Away D f) r) • ratio D hf g.property)
    rw [(mulFrame D f).map_smul, mulFrame_ratio D hf (r • g), mulFrame_ratio D hf g]
    change algebraMap B (Localization.Away f) (r • (g : B)) =
      (algebraMap R (Away D f) r).val * algebraMap B (Localization.Away f) (g : B)
    rw [chartScalar_val, Algebra.smul_def, map_mul]

end Fractions

section Sections

variable {S : Scheme.{u}} {A : QCGradedAlgebra S} (G : Gluing A (relativeProj S A))
  {N : (X A).Modules} (T : TwistingData G N)

private theorem cover_pullbackOpen (hA : GeneratedInDegreeOne A) (U : S.affineOpens) :
    pullbackOpen A U ≤ ⨆ f : LocalDegreeOne A U, standardOpen G U f := by
  intro x hx
  obtain ⟨y, -, hy⟩ :=
    Scheme.exists_preimage_of_isPullback (G.isPullback U) ⟨_, hx⟩ x rfl
  have hcover : (⨆ f : LocalDegreeOne A U,
      Proj.basicOpen (A.grading U.1) (f : A.ring U.1)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' _ _ (fun f => ⟨1, f.property⟩) (hA U)
  have hymem : y ∈ ⨆ f : LocalDegreeOne A U,
      Proj.basicOpen (A.grading U.1) (f : A.ring U.1) := by rw [hcover]; trivial
  obtain ⟨f, hf⟩ := TopologicalSpace.Opens.mem_iSup.mp hymem
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨f, ⟨y, hf, hy⟩⟩

private theorem chartRatio_add (U : S.affineOpens) (f g h : LocalDegreeOne A U) :
    chartRatio G U f (g + h) = chartRatio G U f g + chartRatio G U f h := by
  let e := standardOpenRingIso G U f
  apply e.injective
  rw [map_add, standardOpenRingIso_ratio G U f (g + h),
    standardOpenRingIso_ratio G U f g, standardOpenRingIso_ratio G U f h]
  exact map_add (degreeOneRatioLinear (A.grading U.1) f.property) g h

private theorem chartRatio_smul (U : S.affineOpens) (f g : LocalDegreeOne A U)
    (r : Γ(S, U.1)) :
    chartRatio G U f (r • g) =
      (relativeProj S A).hom.appLE U.1 (standardOpen G U f) (standardOpen_le G U f) r *
        chartRatio G U f g := by
  let e := standardOpenRingIso G U f
  apply e.injective
  rw [map_mul, standardOpenRingIso_ratio G U f (r • g),
    standardOpenRingIso_scalar G U f r, standardOpenRingIso_ratio G U f g]
  let ρ := degreeOneRatioLinear (A.grading U.1) f.property
  change ρ (r • g) = algebraMap Γ(S, U.1) _ r * ρ g
  rw [ρ.map_smul, Algebra.smul_def]

private theorem sections_add (hA : GeneratedInDegreeOne A) (U : S.affineOpens)
    (g h : LocalDegreeOne A U) :
    T.sections U (g + h) = T.sections U g + T.sections U h := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (X A : TopCat) :=
    (SheafOfModules.toSheaf (X A).ringCatSheaf).obj N
  refine F.eq_of_locally_eq' (standardOpen G U) (pullbackOpen A U)
    (fun f => homOfLE (standardOpen_le G U f)) (cover_pullbackOpen G hA U) _ _ ?_
  intro f
  let hf := standardOpen_le G U f
  change restrictModule hf (T.sections U (g + h)) =
    N.presheaf.map (homOfLE hf).op (T.sections U g + T.sections U h)
  rw [map_add]
  change restrictModule hf (T.sections U (g + h)) =
    restrictModule hf (T.sections U g) + restrictModule hf (T.sections U h)
  rw [T.value U f (g + h), T.value U f g, T.value U f h, chartRatio_add, add_smul]

private theorem sections_smul (hA : GeneratedInDegreeOne A) (U : S.affineOpens)
    (r : Γ(S, U.1)) (g : LocalDegreeOne A U) :
    T.sections U (r • g) = (relativeProj S A).hom.app U.1 r • T.sections U g := by
  let F : TopCat.Sheaf AddCommGrpCat.{u} (X A : TopCat) :=
    (SheafOfModules.toSheaf (X A).ringCatSheaf).obj N
  refine F.eq_of_locally_eq' (standardOpen G U) (pullbackOpen A U)
    (fun f => homOfLE (standardOpen_le G U f)) (cover_pullbackOpen G hA U) _ _ ?_
  intro f
  let hf := standardOpen_le G U f
  change restrictModule hf (T.sections U (r • g)) =
    N.presheaf.map (homOfLE hf).op ((relativeProj S A).hom.app U.1 r • T.sections U g)
  rw [N.map_smul]
  change restrictModule hf (T.sections U (r • g)) =
    (relativeProj S A).hom.appLE U.1 (standardOpen G U f) hf r •
      restrictModule hf (T.sections U g)
  rw [T.value U f (r • g), T.value U f g, chartRatio_smul, mul_smul]

set_option backward.isDefEq.respectTransparency false in
private def affineSectionMap (hA : GeneratedInDegreeOne A) (U : S.affineOpens) :
    Γ(A.degree 1, U.1) →ₗ[Γ(S, U.1)]
      Γ((Scheme.Modules.pushforward (relativeProj S A).hom).obj N, U.1) where
  toFun m := T.sections U (A.degreeSections U.1 1 m)
  map_add' m n := by
    change T.sections U (A.degreeSections U.1 1 (m + n)) =
      T.sections U (A.degreeSections U.1 1 m) + T.sections U (A.degreeSections U.1 1 n)
    rw [map_add, sections_add G T hA]
  map_smul' r m := by
    change T.sections U (A.degreeSections U.1 1 (r • m)) =
      (relativeProj S A).hom.app U.1 r • T.sections U (A.degreeSections U.1 1 m)
    rw [map_smul, sections_smul G T hA]

set_option backward.isDefEq.respectTransparency false in
private theorem affineSectionMap_restrict (hA : GeneratedInDegreeOne A)
    {U V : S.affineOpens} (h : V ≤ U) (m : Γ(A.degree 1, U.1)) :
    restrictModule h (affineSectionMap G T hA U m) =
      affineSectionMap G T hA V (restrictModule h m) := by
  change restrictModule ((relativeProj S A).hom.preimage_mono h)
      (T.sections U (A.degreeSections U.1 1 m)) =
    T.sections V (A.degreeSections V.1 1 (restrictModule h m))
  rw [T.restrict_sections h]
  congr 1
  apply Subtype.ext
  exact (A.degreeSections_res h 1 m).symm

end Sections

open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private moduleHom_naturality restrictModule_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

set_option backward.isDefEq.respectTransparency false in
theorem tautologicalDegreeOneQuotient : TautologicalDegreeOneQuotientStatement.{u} := by
  intro S A hA G T
  dsimp only
  let t := (relativeProj S A).hom
  let L := twisting S A
  let a : A.degree 1 ⟶ (Scheme.Modules.pushforward t).obj L :=
    moduleHomFromAffine (affineSectionMap G T hA)
      (fun {U V} h m => affineSectionMap_restrict G T hA (U := U) (V := V) h m)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction t
  let q := (adj.homEquiv (A.degree 1) L).symm a
  have hq (U : S.affineOpens) (m : Γ(A.degree 1, U.1)) :
      q.app (t ⁻¹ᵁ U.1) (pullSection t (A.degree 1) U.1 m) =
        T.sections U (A.degreeSections U.1 1 m) := by
    have hh : adj.homEquiv (A.degree 1) L q = a :=
      (adj.homEquiv (A.degree 1) L).apply_symm_apply a
    have he : (adj.homEquiv (A.degree 1) L q).app U.1 m =
        q.app (t ⁻¹ᵁ U.1) (pullSection t (A.degree 1) U.1 m) := by
      rw [Adjunction.homEquiv_unit]
      rfl
    rw [← he, hh]
    exact moduleHomFromAffine_app _ _ U m
  refine ⟨q, hq, ?_⟩
  intro W y hy
  have hc := SchemeFoundations.ProjTwistingLine.standardCover S A hA G
  have hymem : y ∈ ⨆ (U : S.affineOpens) (f : LocalDegreeOne A U), standardOpen G U f := by
    rw [hc]
    trivial
  obtain ⟨U, hyU⟩ := TopologicalSpace.Opens.mem_iSup.mp hymem
  obtain ⟨f, hyf⟩ := TopologicalSpace.Opens.mem_iSup.mp hyU
  let V := W ⊓ standardOpen G U f
  let hf : V ≤ standardOpen G U f := inf_le_right
  let h : V ≤ t ⁻¹ᵁ U.1 := hf.trans (standardOpen_le G U f)
  let m := (A.degreeSections U.1 1).symm f
  let s := pullSection t (A.degree 1) U.1 m
  have hs : q.app V (restrictModule h s) = restrictModule h (T.sections U f) := by
    have hm : q.app (t ⁻¹ᵁ U.1) s = T.sections U f := by
      simpa only [m, LinearEquiv.apply_symm_apply] using hq U m
    exact (moduleHom_naturality q h s).symm.trans (congrArg (restrictModule h) hm)
  refine ⟨V, inf_le_left, ⟨hy, hyf⟩, ?_⟩
  intro z
  obtain ⟨r, hr⟩ :=
    ((isIso_sectionMap_iff _).mp (T.isFrame U f) V hf).2 z
  refine ⟨r • restrictModule h s, ?_⟩
  rw [q.app_smul, hs]
  change r • restrictModule hf (restrictModule (standardOpen_le G U f) (T.sections U f)) = z at hr
  rw [restrictModule_comp] at hr
  exact hr

end SchemeFoundations.ProjTautologicalQuotient
