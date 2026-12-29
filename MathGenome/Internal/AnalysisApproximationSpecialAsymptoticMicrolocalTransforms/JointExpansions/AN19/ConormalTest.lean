import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConormalTest
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SupportPair
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ComplexForms
import Mathlib.Algebra.Homology.SingleHomology

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter HomologicalComplex
open scoped Manifold ContDiff Topology
universe u
namespace JointExpansions.AN19
open SheafSpec ConormalSpec PairSpec TopCat.Presheaf
local instance vecFilteredTest : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X : TopCat.{u}} [EnoughInjectives (VectorSheaf X)]

private lemma monoStart {C : Type*} [Category* C] [Abelian C]
    {A : C} {I : CochainComplex C ℤ}
    (i : (CochainComplex.singleFunctor C 0).obj A ⟶ I) [QuasiIso i] :
    Mono (i.f 0) := by
  let K := (CochainComplex.singleFunctor C 0).obj A
  have : IsIso (K.homologyπ 0) := K.isIso_homologyπ (-1) 0 (by simp) rfl
  have : IsIso (K.iCycles 0) := K.isIso_iCycles 0 1 (by simp) rfl
  have : Mono (cyclesMap i 0) := mono_of_mono_fac (homologyπ_naturality i 0).symm
  have : Mono (K.iCycles 0 ≫ i.f 0) := by rw [← cyclesMap_i]; infer_instance
  rw [← IsIso.inv_hom_id_assoc (K.iCycles 0) (i.f 0)]; infer_instance

private lemma startZero {C : Type*} [Category* C] [Abelian C]
    {A : C} {I : CochainComplex C ℤ} [I.IsStrictlyGE 0]
    (i : (CochainComplex.singleFunctor C 0).obj A ⟶ I)
    (T : C ⥤ Vec.{u}) [T.PreservesZeroMorphisms]
    (h : IsZero (((T.mapHomologicalComplex _).obj I).homology 0)) :
    T.map (i.f 0) = 0 := by
  let J := (T.mapHomologicalComplex _).obj I
  have : IsIso (J.homologyπ 0) :=
    J.isIso_homologyπ (-1) 0 (by simp) ((T.map_isZero (I.isZero_of_isStrictlyGE 0 (-1))).eq_of_src _ _)
  have z : IsZero (J.cycles 0) := h.of_iso (asIso (J.homologyπ 0))
  have e : T.map (i.f 0) ≫ J.d 0 1 = 0 := by
    change _ ≫ T.map (I.d 0 1) = _
    rw [← T.map_comp, i.comm]
    simp
  rw [← J.liftCycles_i (T.map (i.f 0)) 1 (by simp) e, z.eq_of_tgt (J.liftCycles _ _ _ e) 0,
    zero_comp]

lemma survives (F : VectorSheaf X) (x : X) (Z : Set X)
    (hx : x ∈ vectorSupport F)
    (h : (stalkFunctor Vec.{u} x).map (MicroSpec.restriction
      (⟨interior Zᶜ,isOpen_interior⟩ : Opens X) F.obj) = 0) :
    ¬ IsZero (MicroSpec.sheafLocalCohomology F Z x 0) := by
  intro hz
  let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
  let K := (CochainComplex.singleFunctor _ 0).obj F
  obtain ⟨i,hi,_,hb⟩ := resolution_spec K 0
  have hm : Mono (i.f 0) := monoStart i
  let S := stalkFunctor Vec.{u} x
  let T := MicroSpec.supportedStalk D x
  have z : T.map (i.f 0) = 0 := startZero i T hz
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 F
  let a := e.inv ≫ i.f 0
  have za : T.map a = 0 := by rw [Functor.map_comp,z,comp_zero]
  let : AB5OfSize.{u,u} Vec.{u} := ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u})⟩
  let r := MicroSpec.restriction D F.obj
  have : PreservesFiniteLimits S := by
    unfold S stalkFunctor
    refine @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ ?_ ?_
    · exact ⟨fun J => whiskeringLeft_preservesLimitsOfShape J _⟩
    · infer_instance
  have : IsIso (kernel.ι (S.map r)) := kernel.ι_of_zero h
  have : IsIso (S.map (kernel.ι r)) := by
    rw [← kernelComparison_comp_ι]; infer_instance
  have eq : S.map (kernel.ι r) ≫ S.map a.hom = 0 := by
    have nat : (MicroSpec.supported D).map a.hom ≫ (inc D).app _ = kernel.ι r ≫ a.hom := (inc D).naturality _
    rw [← S.map_comp, ← nat, S.map_comp]
    exact (congrArg (fun t => t ≫ S.map ((inc D).app _)) za).trans (zero_comp)
  have : Mono a := by unfold a; infer_instance
  have : Mono (S.map a.hom) := stalk_mono_of_mono a x
  have zz : 𝟙 (S.obj F.obj) = 0 := by
    apply (cancel_mono (S.map a.hom)).mp
    apply (cancel_epi (S.map (kernel.ι r))).mp
    simp [eq]
  obtain ⟨v,hv⟩ := @exists_ne _ hx 0
  exact hv (congrArg (fun t : S.obj F.obj ⟶ S.obj F.obj => t v) zz)

lemma survivesNear (F : VectorSheaf X) (x : X) (Z : Set X)
    (hx : x ∈ vectorSupport F) (U : Opens X) (hu : x ∈ U)
    (h : ∀ W : Opens X, W ≤ U → (W : Set X) ⊆ Zᶜ →
      ∀ s : ↥(F.obj.obj (op W)), s = 0) :
    ¬ IsZero (MicroSpec.sheafLocalCohomology F Z x 0) := by
  apply survives F x Z hx
  let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
  ext t
  obtain ⟨V,hv,hxv,s,rfl⟩ := exists_le_germ_eq F.obj t hu
  rw [stalkFunctor_map_germ_apply]
  have e : (MicroSpec.restriction D F.obj).app (op V) s = 0 :=
    h (V ⊓ D) (inf_le_left.trans hv) (fun _ hy => interior_subset hy.2) _
  rw [e,map_zero]
  rfl

omit [EnoughInjectives (VectorSheaf X)] in
lemma nonzeroLocal {F : VectorSheaf X} {Y : Set X} {V : Type u}
    [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {U : Opens X} (h : constantOn F Y U V) {x : X} (hu : x ∈ U) (hx : x ∈ Y) : x ∈ vectorSupport F := by
  obtain ⟨val,_,im,res⟩ := h
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨a,ha⟩ := (im U le_rfl _).mpr (IsLocallyConstant.const v)
  refine ⟨germ F.obj U x hu a,0,?_⟩
  intro he
  obtain ⟨W,hw,i,j,hij⟩ := germ_eq F.obj x hu
    hu a 0 (by simpa using he)
  rw [map_zero] at hij
  have e := res U W le_rfl (leOfHom i) a ⟨x,hw,hx⟩
  rw [ha] at e
  have q : F.obj.map (homOfLE (leOfHom i)).op a = 0 := hij
  rw [q,map_zero] at e
  exact hv e.symm

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

lemma testInSS {F : VectorSheaf X} {Y : Set X} {V : Type u}
    [AddCommGroup V] [Module ℂ V] {U : Opens X}
    (h : constantOn F Y U V)
    (x : X) (hu : x ∈ U) (hx : x ∈ vectorSupport F) (hy : x ∈ Y)
    (f : X → ℝ) (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 f x)
    (he : ∀ᶠ z in 𝓝 x, z ∈ Y → f z = 0) :
    (⟨x,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f x⟩ : MicroSpec.Cotangent E X) ∈
      MicroSpec.sheafMicrosupport E F := by
  rintro ⟨W,_,hw,ht⟩
  obtain ⟨D,hd,ho,hxD⟩ := mem_nhds_iff.mp he
  apply survivesNear F x _ hx (U ⊓ ⟨D,ho⟩) ⟨hu,hxD⟩ _ (ht x f hf hw 0)
  intro A ha hc s
  obtain ⟨val,inj,_,_⟩ := h
  apply inj A (ha.trans inf_le_left)
  funext z
  exact (hc z.property.1 (show f x ≤ f z.val by
    rw [he.self_of_nhds hy, show f z.val = 0 from hd (ha z.property.1).2 z.property.2])).elim

lemma conormal_subset {F : VectorSheaf X} {Y : Set X}
    (h : constantOn F Y ⊤ (ULift.{u} ℂ)) :
    conormal E Y ⊆ MicroSpec.sheafMicrosupport E F := by
  rintro ⟨x,p⟩ ⟨hx,f,hf,he,hp⟩
  change mfderiv _ _ f x = p at hp
  subst p
  exact testInSS E h x (by simp) (nonzeroLocal h (by simp) hx) hx f (hf.of_le (by simp)) he

lemma zero_subset {F : VectorSheaf X} (h : locallyConstant F) :
    {p : MicroSpec.Cotangent E X | p.proj ∈ vectorSupport F ∧ p.snd = 0} ⊆
      MicroSpec.sheafMicrosupport E F := by
  rintro ⟨x,p⟩ ⟨hx,hp⟩
  change p = 0 at hp
  subst p
  obtain ⟨U,hu,V,_,_,hc⟩ := h x
  simpa only [mfderiv_const] using testInSS E hc x hu hx (Set.mem_univ x)
    (fun _ => 0) contMDiffAt_const (Eventually.of_forall fun _ _ => rfl)

section Upper

lemma relativeVanish {S : ShortComplex (CochainComplex Vec.{u} ℤ)}
    (h : S.ShortExact) (hg : QuasiIso S.g) (q : ℤ) : IsZero (S.X₁.homology q) := by
  apply (h.homology_exact₁ (q-1) q (by simp)).isZero_X₂
  · exact (h.homology_exact₃ (q-1) q (by simp)).epi_f_iff.mp
      (inferInstance : Epi (homologyMap S.g (q-1)))
  · exact (h.homology_exact₂ q).mono_g_iff.mp
      (inferInstanceAs (Mono (homologyMap S.g q)))

omit [EnoughInjectives (VectorSheaf X)] in
private lemma stalkZero {A : X.Presheaf Vec.{u}} (x : X)
    (h : ∀ U : Opens X, x ∈ U → ∃ V ≤ U, x ∈ V ∧ IsZero (A.obj (op V))) :
    IsZero (stalk A x) := by
  have hz : ∀ a : ↥(stalk A x), a = 0 := by
    intro a
    obtain ⟨U,hu,s,rfl⟩ := exists_germ_eq A a
    obtain ⟨V,i,hv,zero⟩ := h U hu
    have := ModuleCat.isZero_iff_subsingleton.mp zero
    rw [← germ_res_apply A (homOfLE i) x hv s, Subsingleton.elim (A.map (homOfLE i).op s) 0,
      map_zero]
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => (hz a).trans (hz b).symm⟩

abbrev sectionsPair (D U : Opens X) (I : VectorCochains X) :=
  (pair D I).map (((evaluation _ _).obj (op U)).mapHomologicalComplex _)

abbrev atOpen {Y : TopCat.{u}} (V : Opens Y) : Y.Presheaf Vec.{u} ⥤ Vec.{u} :=
  (evaluation _ _).obj (op V)
instance evalZeroTest {Y : TopCat.{u}} (V : Opens Y) :
    (atOpen V).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

omit [EnoughInjectives (VectorSheaf X)] in
lemma cofinalStalkHomology (x : X) (A : ShortComplex (X.Presheaf Vec.{u}))
    (h : ∀ U : Opens X, x ∈ U → ∃ V ≤ U, x ∈ V ∧
      IsZero (A.map (atOpen V)).homology) :
    IsZero (A.map (stalkFunctor Vec.{u} x)).homology := by
  let S := stalkFunctor Vec.{u} x
  let : AB5OfSize.{u,u} Vec.{u} := ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J
      (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u})⟩
  have : PreservesFiniteLimits S := by
    unfold S stalkFunctor
    refine @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ ?_ ?_
    · exact ⟨fun J => whiskeringLeft_preservesLimitsOfShape J _⟩
    · infer_instance
  have : PreservesFiniteColimits S := by
    unfold S stalkFunctor
    refine @comp_preservesFiniteColimits _ _ _ _ _ _ _ _ ?_ ?_
    · exact ⟨fun J => whiskeringLeft_preservesColimitsOfShape J _⟩
    · infer_instance
  change IsZero (A.map S).homology
  apply IsZero.of_iso _ (A.mapHomologyIso S)
  apply stalkZero x
  intro U hu
  obtain ⟨V,i,hv,he⟩ := h U hu
  refine ⟨V,i,hv,?_⟩
  let G := (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} ℂ)).obj (op V)
  have : G.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  have : PreservesFiniteLimits G := ⟨fun J => by unfold G; infer_instance⟩
  have : PreservesFiniteColimits G := ⟨fun J => by unfold G; infer_instance⟩
  exact he.of_iso (A.mapHomologyIso G).symm

/-- It suffices to check ordinary restriction on cofinal neighborhoods,
with the same injective complex used on both opens. -/
lemma localVanishOfCofinal (F : VectorSheaf X) (x : X) (Z : Set X)
    (h : let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
         let I := MicroSpec.resolution ((CochainComplex.singleFunctor _ 0).obj F) 0
         ∀ U : Opens X, x ∈ U → ∃ V ≤ U, x ∈ V ∧ QuasiIso (sectionsPair D V I).g)
    (q : ℤ) : IsZero (MicroSpec.sheafLocalCohomology F Z x q) := by
  let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
  let K := (CochainComplex.singleFunctor _ 0).obj F
  let I := MicroSpec.resolution K 0
  obtain ⟨_,_,hi,_⟩ := resolution_spec K 0
  let A := ((pair D I).X₁.sc q)
  apply cofinalStalkHomology x A
  intro U hu
  obtain ⟨V,i,hv,he⟩ := h U hu
  obtain ⟨hs,_⟩ := (JointExpansions.AN19.pairSequences D I).1 V
  exact ⟨V,i,hv,relativeVanish hs he q⟩

end Upper
end JointExpansions.AN19

namespace JointExpansions.AN19
open Metric FormsSpec
variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma downhill (L : B →L[ℝ] ℝ) (h : L ≠ 0) :
    ∃ v : B, ‖v‖ < 1 ∧ L v < 0 := by
  have e : ∃ w, L w < 0 := by
    by_contra! hn
    apply h
    ext w
    have := hn (-w)
    rw [map_neg] at this
    exact le_antisymm (neg_nonneg.mp this) (hn w)
  obtain ⟨w,hw⟩ := e
  have hp : 0 < ‖w‖ + 1 := by positivity
  refine ⟨(‖w‖+1)⁻¹ • w,?_,?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hp]
    linarith
  · rw [map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hw

/-- The strict derivative estimate makes the lower part of every sufficiently
small ball star-shaped about an interior point in a fixed descent direction. -/
lemma lowerBall {f : B → ℝ} {x : B} (hf : ContDiffAt ℝ 1 f x)
    (hn : fderiv ℝ f x ≠ 0) (U D : Opens B) (hx : x ∈ U)
    (hd : ∀ y ∈ U, y ∈ D ↔ f y < f x) :
    ∃ W ≤ U, x ∈ W ∧ contracts W ∧ contracts (W ⊓ D) := by
  let L := fderiv ℝ f x
  obtain ⟨v,hv,hL⟩ := downhill L hn
  let ε := -L v / 4
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp
    ((hf.hasStrictFDerivAt (by decide)).isLittleO.bound he)
  obtain ⟨b,hb,hb'⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  let W : Opens B := ⟨ball x r,isOpen_ball⟩
  have hw : W ≤ U := Set.Subset.trans (ball_subset_ball (min_le_right a b)) hb'
  have bound : ∀ y ∈ W, ∀ z ∈ W, f y - f z - L (y-z) ≤ ε * ‖y-z‖ := by
    intro y hy z hz
    have e : (y,z) ∈ ball (x,x) a := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (mem_ball.mp hy) (min_le_left a b),
        lt_of_lt_of_le (mem_ball.mp hz) (min_le_left a b)⟩
    exact (le_abs_self _).trans (ha' e)
  let p := x + r • v
  have hp : p ∈ W := by
    change dist (x + r • v) x < r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hv
  have ep : L (p-x) = -4 * ε * r := by
    unfold p ε
    rw [add_sub_cancel_left,map_smul,smul_eq_mul]
    ring
  have hpx : p ∈ D := by
    apply (hd p (hw hp)).mpr
    have e := bound p hp x (mem_ball_self hr)
    have d := mem_ball.mp hp
    rw [dist_eq_norm] at d
    nlinarith [mul_lt_mul_of_pos_left d he]
  refine ⟨W,hw,mem_ball_self hr,Model.ball_contracts x hr,
    p,⟨hp,hpx⟩,fun z => (1-z.1) • p + z.1 • z.2,?_,?_,by intro y _; simp⟩
  · exact ((contDiff_const.sub contDiff_fst).smul contDiff_const |>.add
      (contDiff_fst.smul contDiff_snd)).contDiffOn
  rintro ⟨t,y⟩ ⟨⟨ht,ht'⟩,hy,hy'⟩
  let z := (1-t) • p + t • y
  have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hz : z ∈ W := convex_ball x r hp hy ht0 ht (sub_add_cancel _ _)
  refine ⟨hz,(hd z (hw hz)).mpr ?_⟩
  have d : ‖p-y‖ ≤ 2*r := by
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle p x y).trans (add_le_add (mem_ball.mp hp).le
      (by rw [dist_comm]; exact (mem_ball.mp hy).le))
  have dy : ‖y-x‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le
  have byx := (bound y hy x (mem_ball_self hr)).trans (mul_le_mul_of_nonneg_left dy he.le)
  have bzy := bound z hz y hy
  have ez : z-y = (1-t) • (p-y) := by unfold z; module
  rw [ez,map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg ht0,
    show L (p-y) = L (p-x) - L (y-x) by simp only [map_sub]; ring,ep] at bzy
  have fy := (hd y (hw hy)).mp hy'
  have hneg : 0 < ε*r := mul_pos he hr
  change (0 : ℝ) ≤ t at ht
  rcases ht.eq_or_lt with e|e
  · subst t
    simpa [z] using (hd p (hw hp)).mp hpx
  · linarith only [bzy,mul_le_mul_of_nonneg_left byx ht0,
      mul_le_mul_of_nonneg_left d (mul_nonneg he.le ht0),
      mul_nonneg ht0 hneg.le,mul_lt_mul_of_pos_left fy e]
end JointExpansions.AN19

namespace JointExpansions.AN19
open FormsSpec
variable {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

lemma coordinatePair (V : Type u) [AddCommGroup V] [Module ℂ V]
    {f : B → ℝ} {x : B} (hf : ContDiffAt ℝ 1 f x)
    (hn : fderiv ℝ f x ≠ 0) (D : Opens B) :
    ∃ M : Model B V, ∀ U : Opens B, x ∈ U → (∀ y ∈ U, y ∈ D ↔ f y < f x) →
      ∃ W ≤ U, x ∈ W ∧ vanishes M.C W ∧ vanishes M.C (W ⊓ D) ∧
      Function.Bijective (M.C.obj.map (homOfLE (show W ⊓ D ≤ W from inf_le_left)).op) := by
  obtain ⟨M,_,calcM⟩ := complexForms B V
  refine ⟨M,fun U hx hd => ?_⟩
  obtain ⟨W,hw,hxw,hc,hcd⟩ := lowerBall hf hn U D hx hd
  obtain ⟨hwv,ex,allw,_⟩ := (calcM W).2.2 hc
  obtain ⟨hdv,_,alld,_⟩ := (calcM (W ⊓ D)).2.2 hcd
  refine ⟨W,hw,hxw,hwv,hdv,?_,?_⟩
  · intro a b e
    obtain ⟨v,hv⟩ := allw a
    obtain ⟨w,hw'⟩ := allw b
    obtain ⟨p,hp,_⟩ := hcd
    have eq := congrArg (fun s => M.val (W ⊓ D) s ⟨p,hp⟩) e
    dsimp only at eq
    rw [M.res,M.res,hv,hw'] at eq
    apply M.inj
    funext y
    rw [hv,hw',eq]
  · intro a
    obtain ⟨v,hv⟩ := alld a
    obtain ⟨b,hb,_⟩ := ex v
    refine ⟨b,M.inj _ ?_⟩
    funext y
    rw [M.res,hb,hv]
end JointExpansions.AN19

namespace JointExpansions.AN19
open SheafSpec PairSpec
open private compareInjectives from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SupportPair
attribute [local instance] supportAdd
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {C : Type*} [Category* C] [Abelian C] (T : C ⥤ Vec.{u}) [T.PreservesZeroMorphisms]
  (K : CochainComplex C ℕ)

private def mapExtra (i : Option ℕ) :
    extend.X ((T.mapHomologicalComplex _).obj K) i ≅ T.obj (extend.X K i) :=
  match i with
  | some _ => Iso.refl _
  | none => IsZero.iso (isZero_zero _) (T.map_isZero (isZero_zero _))

private lemma mapExtra_d (i j : Option ℕ) :
    (mapExtra T K i).hom ≫ T.map (extend.d K i j) =
      extend.d ((T.mapHomologicalComplex _).obj K) i j ≫ (mapExtra T K j).hom := by
  cases i <;> cases j <;> simp [mapExtra,extend.d]

private def mapExtend :
    (((T.mapHomologicalComplex _).obj K).extend ComplexShape.embeddingUpNat) ≅
      (T.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat) :=
  Hom.isoOfComponents (fun i => mapExtra T K (ComplexShape.embeddingUpNat.r i))
    (fun _ _ _ => mapExtra_d T K _ _)

lemma mapExtendExact
    (h : ∀ n, ((T.mapHomologicalComplex _).obj K).ExactAt n) (q : ℤ) :
    ((T.mapHomologicalComplex _).obj (K.extend ComplexShape.embeddingUpNat)).ExactAt q := by
  refine ExactAt.of_iso ?_ (mapExtend T K)
  by_cases hq : 0 ≤ q
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hq
    exact (extend_exactAt_iff _ ComplexShape.embeddingUpNat (j := n) rfl).mpr (h n)
  · exact extend_exactAt _ _ _ (by intro n; change (n : ℤ) ≠ q; omega)

end

attribute [local instance] vecFilteredTest
lemma supportedResolution {X : TopCat.{u}} [EnoughInjectives (VectorSheaf X)]
    {F : VectorSheaf X} (R : InjectiveResolution F) (x : X) (Z : Set X)
    (h : let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
         ∀ n, (((MicroSpec.supportedStalk D x).mapHomologicalComplex _).obj
            R.cocomplex).ExactAt n) (q : ℤ) :
    IsZero (MicroSpec.sheafLocalCohomology F Z x q) := by
  let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
  let T := MicroSpec.supportedStalk D x
  let K := (CochainComplex.singleFunctor _ 0).obj F
  obtain ⟨i,hi,ii,hb⟩ := resolution_spec K 0
  have := CochainComplex.isKInjective_of_injective (MicroSpec.resolution.{u} K 0) 0
  have := CochainComplex.isKInjective_of_injective R.cochainComplex 0
  obtain ⟨e⟩ := compareInjectives i R.ι' T q
  exact (mapExtendExact T R.cocomplex h q).isZero_homology.of_iso e

abbrev supportedPresheaves {X : TopCat.{u}} (D : Opens X) :=
  sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} ℂ) ⋙ MicroSpec.supported D

instance supportedPresheavesZero {Y : TopCat.{u}} (D : Opens Y) :
    (supportedPresheaves D).PreservesZeroMorphisms := by
  constructor
  intro A B
  exact (MicroSpec.supported D).map_zero A.obj B.obj

lemma supportedResolutionCofinal {X : TopCat.{u}} [EnoughInjectives (VectorSheaf X)]
    {F : VectorSheaf X} (R : InjectiveResolution F) (x : X) (Z : Set X)
    (h : let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
         ∀ U : Opens X, x ∈ U → ∃ V ≤ U, x ∈ V ∧ ∀ n,
           (((supportedPresheaves D ⋙ atOpen V).mapHomologicalComplex _).obj
             R.cocomplex).ExactAt n) (q : ℤ) :
    IsZero (MicroSpec.sheafLocalCohomology F Z x q) := by
  let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
  refine supportedResolution R x Z ?_ q
  intro _ n
  rw [exactAt_iff_isZero_homology]
  apply cofinalStalkHomology x ((R.cocomplex.sc n).map (supportedPresheaves D))
  intro U hu
  obtain ⟨V,i,hv,he⟩ := h U hu
  exact ⟨V,i,hv,(he n).isZero_homology⟩

end JointExpansions.AN19

namespace JointExpansions.AN19
open SheafSpec ConormalSpec PairSpec TopCat.Presheaf
attribute [local instance] vecFilteredTest
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace LocalPair

section
variable {X Y : TopCat.{u}} {F : VectorSheaf X}

abbrev ev (U : Opens X) : VectorSheaf X ⥤ Vec.{u} :=
  sheafToPresheaf _ _ ⋙ atOpen U

instance (U : Opens X) : (ev U).Additive where
  map_add := by intros; rfl

instance (U : Opens X) : PreservesFiniteLimits (ev U) := by
  have : PreservesFiniteLimits (atOpen U) := show PreservesFiniteLimits ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} ℂ)).obj (op U)) from ⟨fun _ => by infer_instance⟩
  unfold ev
  exact comp_preservesFiniteLimits _ _

/-- Positive-degree vanishing on an open, computed by any injective resolution. -/
def acyclicOn (F : VectorSheaf X) (U : Opens X) :=
  ∀ (R : InjectiveResolution F) (k : ℕ),
    (((ev U).mapHomologicalComplex _).obj R.cocomplex).ExactAt (k+1)

/-- Push an injective resolution through an exact functor preserving injectives. -/
def transport {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (T : C ⥤ D) [T.Additive] [T.PreservesInjectiveObjects]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    {A : C} {B : D} (e : B ≅ T.obj A) (R : InjectiveResolution A) :
    InjectiveResolution B where
  cocomplex := (T.mapHomologicalComplex _).obj R.cocomplex
  injective n := T.injective_obj _
  ι := (CochainComplex.single₀ _).map e.hom ≫
    (singleMapHomologicalComplex T (.up ℕ) 0).inv.app A ≫
    (T.mapHomologicalComplex _).map R.ι
  quasiIso := by infer_instance

lemma acyclicOn_iff (U : Opens X) (R : InjectiveResolution F) :
    acyclicOn F U ↔ ∀ k : ℕ, (((ev U).mapHomologicalComplex _).obj R.cocomplex).ExactAt (k+1) := by
  refine ⟨fun h => h R,fun h S k => ?_⟩
  let e := (ev U).mapHomotopyEquiv (R.homotopyEquiv S)
  exact (exactAt_iff_of_quasiIsoAt e.hom _).mp (h k)

lemma acyclicOnModel {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [AddCommGroup V] [Module ℂ V] {M : FormsSpec.Model B V} {U : Opens B}
    (h : FormsSpec.vanishes M.C U) : acyclicOn M.C U := by
  intro R k
  rw [exactAt_iff' _ k (k+1) (k+2) (by simp) (by simp)]
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  intro a
  refine ⟨h R k a,?_⟩
  rintro ⟨b,rfl⟩
  simp only [← ModuleCat.comp_apply, ShortComplex.zero]
  rfl

instance (U : Opens X) : (restrictVectors X U).Additive where
  map_add := by intros; rfl

lemma resEpi (U : Opens X) {G : VectorSheaf X} (f : F ⟶ G) [Epi f] :
    Epi ((restrictVectors X U).map f) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro V t x hx
  have loc := (TopCat.Sheaf.isLocallySurjective_iff_epi f).mpr inferInstance
  obtain ⟨W,hW,⟨s,hs⟩,hy⟩ := (TopCat.Presheaf.isLocallySurjective_iff f.hom).mp loc
    (U.isOpenEmbedding.functor.obj V) t x.val ⟨x,hx,rfl⟩
  let A := (Opens.map U.inclusion').obj W
  have le : A ≤ V := by
    intro z hz
    obtain ⟨y,hy,e⟩ := hW hz
    exact (show y = z from Subtype.ext e) ▸ hy
  have i : U.isOpenEmbedding.functor.obj A ≤ W := by
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  refine ⟨A,le,⟨F.obj.map (homOfLE i).op s,?_⟩,hy⟩
  change f.hom.app _ (F.obj.map _ s) = G.obj.map (U.isOpenEmbedding.functor.map (homOfLE le)).op t
  rw [← ModuleCat.comp_apply, f.hom.naturality, ModuleCat.comp_apply, hs,restrictOpen,TopCat.Presheaf.restrict, ← G.obj.map_comp_apply]
  congr 2

instance (U : Opens X) : PreservesFiniteLimits (restrictVectors X U) := by
  unfold restrictVectors
  infer_instance

instance (U : Opens X) : PreservesFiniteColimits (restrictVectors X U) := by
  have iff := (Functor.exact_tfae (restrictVectors X U)).out 1 4
  refine (iff.mp ?_).2
  intro S h
  have := h.mono_f
  have := h.epi_g
  exact { exact := h.exact.map_of_mono_of_preservesKernel _ h.mono_f inferInstance
          mono_f := inferInstanceAs (Mono ((restrictVectors X U).map S.f))
          epi_g := resEpi U S.g }

lemma acyclicOnRestrict (U : Opens X) (V : Opens ((Opens.toTopCat X).obj U)) :
    acyclicOn ((restrictVectors X U).obj F) V ↔ acyclicOn F (U.isOpenEmbedding.functor.obj V) := by
  have := restrictVectors_preservesInjectives X U
  let R := injectiveResolution F
  rw [acyclicOn_iff _ (transport (restrictVectors X U) (Iso.refl _) R),acyclicOn_iff _ R]
  rfl

lemma acyclicOnIso {G : VectorSheaf X} (e : F ≅ G) (U : Opens X) :
    acyclicOn F U ↔ acyclicOn G U := by
  let R := injectiveResolution G
  rw [acyclicOn_iff _ (transport (𝟭 (VectorSheaf X)) (B := F) e R),acyclicOn_iff _ R]
  rfl

lemma acyclicOnDirect (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i) (U : Opens Y) :
    acyclicOn ((direct i).obj F) U ↔ acyclicOn F ((Opens.map i).obj U) := by
  obtain ⟨hl,hc,hj⟩ := directExact i hi
  have : (direct i).Additive := ⟨by intros; rfl⟩
  let R := injectiveResolution F
  rw [acyclicOn_iff _ (transport (direct i) (Iso.refl _) R),acyclicOn_iff _ R]
  rfl

abbrev onOpen (U : Opens X) := (ev U).mapHomologicalComplex (.up ℕ)

/-- Sections preserve the augmentation kernel, even on opens with higher cohomology. -/
lemma degreeZero (R : InjectiveResolution F) (U : Opens X) :
    QuasiIsoAt ((onOpen U).map R.ι) 0 := by
  let K := (onOpen U).obj ((CochainComplex.single₀ _).obj F)
  let J := (onOpen U).obj R.cocomplex
  let a := (onOpen U).map R.ι
  have hk := isLimitForkMapOfIsLimit' (ev U) R.ι_f_zero_comp_complex_d R.isLimitKernelFork
  let e := hk.conePointUniqueUpToIso (J.cyclesIsKernel 0 1 (by simp))
  have he : e.hom ≫ J.iCycles 0 = a.f 0 :=
    hk.conePointUniqueUpToIso_hom_comp _ WalkingParallelPair.zero
  have : IsIso (K.iCycles 0) := K.isIso_iCycles 0 1 (by simp) (by
    exact ((ev U).map_isZero (isZero_single_obj_X (.up ℕ) 0 F 1 (by decide))).eq_of_tgt _ _)
  have ec : cyclesMap a 0 = K.iCycles 0 ≫ e.hom := by
    rw [← cancel_mono (J.iCycles 0), cyclesMap_i,Category.assoc,he]
  have : IsIso (cyclesMap a 0) := by rw [ec]; infer_instance
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (homologyMap a 0)
  rw [← isIso_comp_left_iff (K.homologyπ 0), homologyπ_naturality]
  infer_instance

def rest {U W : Opens X} (i : W ≤ U) : ev U ⟶ ev W where
  app A := A.obj.map (homOfLE i).op
  naturality _ _ f := (f.hom.naturality _).symm

def acyclicPair (F : VectorSheaf X) (U D : Opens X) :=
  acyclicOn F U ∧ acyclicOn F (U ⊓ D) ∧
  Function.Bijective (F.obj.map (homOfLE (show U ⊓ D ≤ U from inf_le_left)).op)

/-- The restriction on sections is an isomorphism in degree zero. Both positive-degree groups vanish. -/
lemma restrictionQuasiIso {U D : Opens X} (h : acyclicPair F U D) (R : InjectiveResolution F) :
    QuasiIso (((rest (show U ⊓ D ≤ U from inf_le_left)).mapHomologicalComplex
      (.up ℕ)).app R.cocomplex) := by
  let τ := (rest (show U ⊓ D ≤ U from inf_le_left)).mapHomologicalComplex (.up ℕ)
  let A := (CochainComplex.single₀ _).obj F
  have iso : IsIso (τ.app A) := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
    intro n
    cases n with
    | zero => exact (ConcreteCategory.isIso_iff_bijective _).mpr h.2.2
    | succ n =>
      have z : IsZero (A.X (n+1)) := isZero_single_obj_X _ _ _ _ (by simp)
      exact IsZero.isIso ((ev U).map_isZero z) ((ev (U ⊓ D)).map_isZero z) _
  rw [quasiIso_iff]
  rintro (_|k)
  · have := degreeZero R U
    have := degreeZero R (U ⊓ D)
    change QuasiIsoAt (τ.app R.cocomplex) 0
    rw [← quasiIsoAt_iff_comp_left ((onOpen U).map R.ι)]
    have eq : (onOpen U).map R.ι ≫ τ.app R.cocomplex =
        τ.app A ≫ (onOpen (U ⊓ D)).map R.ι := τ.naturality _
    rw [eq]
    infer_instance
  · exact (quasiIsoAt_iff_exactAt _ _ (h.1 R k)).mpr (h.2.1 R k)

lemma relativeNat {S : ShortComplex (CochainComplex Vec.{u} ℕ)}
    (h : S.ShortExact) (hg : QuasiIso S.g) (q : ℕ) : S.X₁.ExactAt q := by
  rw [exactAt_iff_isZero_homology]
  have hf : homologyMap S.f q = 0 :=
    (h.homology_exact₂ q).mono_g_iff.mp (inferInstanceAs (Mono (homologyMap S.g q)))
  cases q with
  | zero =>
    have := h.mono_f
    have : Mono (homologyMap S.f 0) :=
      mono_homologyMap_of_mono_of_not_rel S.f 0 (by simp)
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (cancel_mono (homologyMap S.f 0)).mp
    simp [hf]
  | succ k =>
    apply (h.homology_exact₁ k (k+1) rfl).isZero_X₂ _ hf
    exact (h.homology_exact₃ k (k+1) rfl).epi_f_iff.mp
      (inferInstance : Epi (homologyMap S.g k))

lemma relative {U D : Opens X} (h : acyclicPair F U D) (R : InjectiveResolution F) (n : ℕ) :
    (((supportedPresheaves D ⋙ atOpen U).mapHomologicalComplex _).obj
             R.cocomplex).ExactAt n := by
  let J := ((sheafToPresheaf _ _).mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let S := ShortComplex.mk (((inc D).mapHomologicalComplex _).app J)
    (((res D).mapHomologicalComplex _).app J) (by
      ext1 k
      exact kernel.condition _)
  let G := atOpen U
  have : PreservesFiniteLimits G := show PreservesFiniteLimits ((evaluation (Opens X)ᵒᵖ
    (ModuleCat.{u} ℂ)).obj (op U)) from ⟨fun _ => by infer_instance⟩
  have : PreservesFiniteColimits G := show PreservesFiniteColimits ((evaluation (Opens X)ᵒᵖ
    (ModuleCat.{u} ℂ)).obj (op U)) from ⟨fun _ => by infer_instance⟩
  let P := S.map (G.mapHomologicalComplex _)
  refine relativeNat (S := P) ?_ (restrictionQuasiIso h R) n
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  let r := MicroSpec.restriction D (R.cocomplex.X k).obj
  have : Epi r := by
    refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ ?_
    intro W
    exact injectiveRestriction (R.cocomplex.X k) (homOfLE inf_le_left)
  have h' : (ShortComplex.mk (kernel.ι r) r (kernel.condition r)).ShortExact :=
    { exact := ShortComplex.exact_kernel r }
  exact h'.map_of_exact G

lemma localVanish [EnoughInjectives (VectorSheaf X)] (x : X) (Z : Set X)
    (h : ∀ U : Opens X, x ∈ U → ∃ V ≤ U, x ∈ V ∧ acyclicPair F V ⟨interior Zᶜ,isOpen_interior⟩)
    (q : ℤ) : IsZero (MicroSpec.sheafLocalCohomology F Z x q) := by
  refine supportedResolutionCofinal (injectiveResolution F) x Z ?_ q
  intro _ U hx
  obtain ⟨V,i,hv,hp⟩ := h U hx
  exact ⟨V,i,hv,relative hp _⟩

/-- The same criterion for an arbitrary nested pair. -/
def nested (F : VectorSheaf X) (U W : Opens X) (i : W ≤ U) :=
  acyclicOn F U ∧ acyclicOn F W ∧ IsIso (F.obj.map (homOfLE i).op)

lemma nestedIso {G : VectorSheaf X} (e : F ≅ G) {U W : Opens X} {i : W ≤ U}
    (h : nested G U W i) : nested F U W i := by
  refine ⟨(acyclicOnIso e _).mpr h.1,(acyclicOnIso e _).mpr h.2.1,?_⟩
  have := h.2.2
  have : IsIso e.hom.hom := (sheafToPresheaf _ _).map_isIso e.hom
  rw [← isIso_comp_right_iff _ (e.hom.hom.app (op W)),e.hom.hom.naturality]
  infer_instance

lemma nestedRestrict (U : Opens X) {A B : Opens ((Opens.toTopCat X).obj U)} {i : B ≤ A} :
    nested ((restrictVectors X U).obj F) A B i ↔
      nested F (U.isOpenEmbedding.functor.obj A) (U.isOpenEmbedding.functor.obj B)
        (U.isOpenEmbedding.functor.map (homOfLE i)).le := by
  unfold nested
  rw [acyclicOnRestrict,acyclicOnRestrict]
  rfl

lemma nestedDirect (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i) {A B : Opens Y} {j : B ≤ A} :
    nested ((direct i).obj F) A B j ↔
      nested F ((Opens.map i).obj A) ((Opens.map i).obj B) ((Opens.map i).map (homOfLE j)).le := by
  unfold nested
  rw [acyclicOnDirect i hi,acyclicOnDirect i hi]
  rfl

lemma nestedEq {U W A B : Opens X} {i : W ≤ U} {j : B ≤ A} (e : U = A) (d : W = B)
    (h : nested F A B j) : nested F U W i := by subst A B; exact h

lemma pairRestrict {U D : Opens X} (G : VectorSheaf ((Opens.toTopCat X).obj U))
    (e : (restrictVectors X U).obj F ≅ G)
    (h : nested G ⊤ ((Opens.map U.inclusion').obj D) le_top) : acyclicPair F U D := by
  have a := (nestedRestrict U).mp (nestedIso e h)
  have b : nested F U (U ⊓ D) inf_le_left := by
    refine nestedEq ?_ ?_ a
    · ext z
      exact ⟨fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩,by rintro ⟨y,_,rfl⟩; exact y.property⟩
    · ext z
      exact ⟨fun hz => ⟨⟨z,hz.1⟩,hz.2,rfl⟩,by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩⟩
  exact ⟨b.1,b.2.1,(ConcreteCategory.isIso_iff_bijective _).mp b.2.2⟩

end

section
variable {X Y : TopCat.{u}} {F : VectorSheaf X}

open FormsSpec Topology
variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [AddCommGroup V] [Module ℂ V]

lemma matchValues {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    {A C : Vec.{u}} (a : A →ₗ[ℂ] (S → V)) (c : C →ₗ[ℂ] (T → V))
    (ha : Function.Injective a) (hc : Function.Injective c)
    (ia : ∀ f, f ∈ Set.range a ↔ IsLocallyConstant f)
    (ic : ∀ f, f ∈ Set.range c ↔ IsLocallyConstant f)
    (b : T → S) (hb : IsEmbedding b) (hs : Function.Surjective b) :
    ∃ e : A ≅ C, ∀ s t, c (e.hom s) t = a s (b t) := by
  have ex (s : A) : ∃ z, c z = a s ∘ b :=
    (ic _).mpr (((ia _).mp ⟨s,rfl⟩).comp_continuous hb.continuous)
  choose g hg using ex
  let l : A →ₗ[ℂ] C :=
    { toFun := g
      map_add' := by
        intro x y
        apply hc
        rw [hg,map_add,map_add,hg,hg]
        rfl
      map_smul' := by
        intro r x
        apply hc
        simp only [hg,map_smul,RingHom.id_apply]
        rfl }
  have bij : Function.Bijective l := by
    constructor
    · intro x y h
      apply ha
      apply hs.injective_comp_right
      exact (hg x).symm.trans ((congrArg c h).trans (hg y))
    · intro y
      let d := Equiv.ofBijective b ⟨hb.injective,hs⟩
      have hd : Continuous d.symm := hb.isInducing.continuous_iff.mpr
        (show Continuous (d ∘ d.symm) by simp; exact continuous_id)
      obtain ⟨s,e⟩ := (ia _).mpr (((ic _).mp ⟨y,rfl⟩).comp_continuous hd)
      refine ⟨s,hc ?_⟩
      change c (g s) = _
      rw [hg,e]
      exact funext fun t => congrArg (c y) (d.symm_apply_apply t)
  exact ⟨(LinearEquiv.ofBijective l bij).toModuleIso,fun s t => congrFun (hg s) t⟩

abbrev sub (U : Opens X) := (Opens.toTopCat X).obj U
abbrev img {U : Opens X} (A : Opens (sub U)) := U.isOpenEmbedding.functor.obj A
lemma img_le {U : Opens X} (A : Opens (sub U)) : img A ≤ U := by
  rintro _ ⟨y,_,rfl⟩
  exact y.property

/-- Identify the ambient restriction with the closed direct image of the coordinate model by comparing locally constant functions on every open. -/
lemma chartIso {Y : Set X} {U : Opens X} (h : constantOn F Y U V)
    (M : Model B V) (W : Opens (Space B)) (i : sub W ⟶ sub U)
    (hi : IsClosedEmbedding i) (hr : ∀ z : sub U, z ∈ Set.range i ↔ z.val ∈ Y) :
    Nonempty ((restrictVectors X U).obj F ≅
      (direct i).obj ((restrictVectors (Space B) W).obj M.C)) := by
  obtain ⟨val,inj,im,r⟩ := h
  let L := (restrictVectors X U).obj F
  let R := (direct i).obj ((restrictVectors (Space B) W).obj M.C)
  let P := fun A => img ((Opens.map i).obj A)
  have ex (A : Opens (sub U)) : ∃ e : L.obj.obj (op A) ≅ R.obj.obj (op A),
      ∀ s (w : sub W) (hw : i w ∈ A),
      M.val (P A) (e.hom s) ⟨w.val,w,hw,rfl⟩ =
      val (img A) (img_le A) s ⟨(i w).val,⟨i w,hw,rfl⟩,(hr _).mp ⟨w,rfl⟩⟩ := by
    have mem (t : P A) : t.val ∈ W := img_le _ t.property
    let j : P A → sub W := fun t => ⟨t.val,mem t⟩
    have jm (t : P A) : i (j t) ∈ A := by
      obtain ⟨w,hw,e⟩ := t.property
      rw [show j t = w from Subtype.ext e.symm]
      exact hw
    let b : P A → ↥((img A : Set X) ∩ Y) := fun t =>
      ⟨(i (j t)).val,⟨_,jm t,rfl⟩,(hr _).mp ⟨j t,rfl⟩⟩
    have hj : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      IsEmbedding.subtypeVal
    have hb : IsEmbedding b := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      (show IsEmbedding (Subtype.val (p := fun x => x ∈ U) ∘ (i ∘ j)) from
        (show IsEmbedding (fun z : sub U => z.val) from IsEmbedding.subtypeVal).comp (hi.isEmbedding.comp hj))
    have hs : Function.Surjective b := by
      rintro ⟨_,⟨z,hz,rfl⟩,hy⟩
      obtain ⟨w,rfl⟩ := (hr z).mpr hy
      exact ⟨⟨w.val,w,hz,rfl⟩,rfl⟩
    obtain ⟨e,he⟩ := matchValues (A := L.obj.obj (op A)) (C := R.obj.obj (op A))
      (val _ (img_le A)) (M.val (P A)) (inj _ _) (M.inj _) (im _ _) (M.image _) b hb hs
    exact ⟨e,fun s w hw => he s ⟨w.val,w,hw,rfl⟩⟩
  choose e he using ex
  let d : L.obj ≅ R.obj := NatIso.ofComponents (fun A => e A.unop) (by
    intro A D f
    ext s
    apply M.inj (P D.unop)
    funext t
    obtain ⟨_,w,hw,rfl⟩ := t
    have l : img D.unop ≤ img A.unop := (U.isOpenEmbedding.functor.map f.unop).le
    have m : P D.unop ≤ P A.unop := (W.isOpenEmbedding.functor.map ((Opens.map i).map f.unop)).le
    exact (he D.unop (L.obj.map f s) w hw).trans ((r _ _ (img_le A.unop) l s _).trans
      ((he A.unop s w (f.unop.le hw)).symm.trans (M.res m (e A.unop |>.hom <| s) ⟨w.val,w,hw,rfl⟩).symm)))
  exact ⟨⟨⟨d.hom⟩,⟨d.inv⟩,Sheaf.hom_ext d.hom_inv_id,Sheaf.hom_ext d.inv_hom_id⟩⟩

lemma shrink {Y : Set X} {U A : Opens X} (h : constantOn F Y U V) (ha : A ≤ U) :
    constantOn F Y A V := by
  obtain ⟨val,inj,im,r⟩ := h
  exact ⟨fun W i => val W (i.trans ha),fun W i => inj W _,fun W i => im W _,
    fun W D i j => r W D (i.trans ha) j⟩

lemma transfer {Y : Set X} {U D : Opens X} (h : constantOn F Y U V)
    (M : Model B V) (W : Opens (Space B)) (i : sub W ⟶ sub U)
    (hi : IsClosedEmbedding i) (hr : ∀ z : sub U, z ∈ Set.range i ↔ z.val ∈ Y)
    (D' : Opens B) (hd : ∀ w : sub W, (i w).val ∈ D ↔ w.val ∈ D')
    (hw : vanishes M.C W) (hw' : vanishes M.C (W ⊓ D'))
    (bij : Function.Bijective (M.C.obj.map (homOfLE (show W ⊓ D' ≤ W from inf_le_left)).op)) :
    acyclicPair F U D := by
  obtain ⟨e⟩ := chartIso h M W i hi hr
  apply pairRestrict _ e
  apply (nestedDirect i hi).mpr
  apply (nestedRestrict W).mpr
  refine nestedEq (A := W) (B := W ⊓ D') (j := inf_le_left) ?_ ?_
    ⟨acyclicOnModel hw,acyclicOnModel hw',(ConcreteCategory.isIso_iff_bijective _).mpr bij⟩
  · ext z
    exact ⟨by rintro ⟨y,_,rfl⟩; exact y.property, fun hz => ⟨⟨z,hz⟩,trivial,rfl⟩⟩
  · ext z
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact ⟨y.property,(hd y).mp hy⟩,
      fun hz => ⟨⟨z,hz.1⟩,(hd _).mpr hz.2,rfl⟩⟩

lemma acyclicOnZero (U : Opens X) (h : IsZero F) : acyclicOn F U := by
  have := h.injective
  rw [acyclicOn_iff U (InjectiveResolution.self F)]
  intro n
  apply ExactAt.of_isZero
  exact (ev U).map_isZero (isZero_single_obj_X (.up ℕ) 0 F (n+1) (by simp))

lemma zeroNear [EnoughInjectives (VectorSheaf X)] {U : Opens X} (x : X) (hx : x ∈ U)
    (h : ∀ A : Opens X, A ≤ U → Subsingleton ↥(F.obj.obj (op A))) (Z : Set X) (q : ℤ) :
    IsZero (MicroSpec.sheafLocalCohomology F Z x q) := by
  have z : ∀ A : Opens X, A ≤ U → IsZero ((restrictVectors X A).obj F) := by
    intro A ha
    apply (IsZero.iff_id_eq_zero _).mpr
    apply Sheaf.hom_ext
    ext B s
    exact (h (img B.unop) ((img_le B.unop).trans ha)).elim _ _
  apply localVanish x Z _ q
  intro W hw
  let A := W ⊓ U
  let D : Opens X := ⟨interior Zᶜ,isOpen_interior⟩
  refine ⟨A,inf_le_left,⟨hw,hx⟩,?_⟩
  apply pairRestrict _ (Iso.refl _)
  have hz := z A inf_le_right
  refine ⟨acyclicOnZero _ hz,acyclicOnZero _ hz,?_⟩
  exact IsZero.isIso ((ev _).map_isZero hz) ((ev _).map_isZero hz) _

end

section
variable {X Y : TopCat.{u}} {F : VectorSheaf X}

open FormsSpec Topology
variable {B V : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [AddCommGroup V] [Module ℂ V]
variable [FiniteDimensional ℝ B] [EnoughInjectives (VectorSheaf X)]
/-- Realize small coordinate balls as intersections with ambient opens. Only the germ of the open lower set is used. -/
lemma onParam {Y : Set X} (hy : IsClosed Y) {U : Opens X} (h : constantOn F Y U V)
    {x : X} (hu : x ∈ U) (g : B → X) (b : B) (gb : g b = x) (O : Opens B)
    (ho : b ∈ O) (hg : IsEmbedding (fun t : O => g t))
    (hr : ∀ z ∈ U, z ∈ Y ↔ z ∈ g '' (O : Set B))
    (φ : X → ℝ) (hc : ∀ᶠ z in 𝓝 x, ContinuousAt φ z)
    (hf : ContDiffAt ℝ 1 (φ ∘ g) b) (hn : fderiv ℝ (φ ∘ g) b ≠ 0)
    (q : ℤ) : IsZero (MicroSpec.sheafLocalCohomology F {y | φ x ≤ φ y} x q) := by
  let D : Opens X := ⟨interior {y | φ x ≤ φ y}ᶜ,isOpen_interior⟩
  let P : Opens B := ⟨interior (g ⁻¹' (D : Set X)),isOpen_interior⟩
  have memP (t : B) (ht : t ∈ O) : t ∈ P ↔ g t ∈ D := by
    refine ⟨fun h => interior_subset (s := g ⁻¹' (D : Set X)) h,fun h => mem_interior_iff_mem_nhds.mpr ?_⟩
    have cg : ContinuousAt g t := (continuousWithinAt_iff_continuousAt (O.isOpen.mem_nhds ht)).mp
      ((continuousWithinAt_iff_continuousAt_domRestrict g ht).mpr (hg.continuous.continuousAt))
    exact cg (D.isOpen.mem_nhds h)
  obtain ⟨M,hm⟩ := coordinatePair V hf hn P
  refine localVanish x _ ?_ q
  intro A ha
  obtain ⟨N,hN,hno,hxn⟩ := mem_nhds_iff.mp hc
  let L : Opens X := A ⊓ U ⊓ ⟨N,hno⟩
  have hl : x ∈ L := ⟨⟨ha,hu⟩,hxn⟩
  have cg : ContinuousAt g b := (continuousWithinAt_iff_continuousAt (O.isOpen.mem_nhds ho)).mp
    ((continuousWithinAt_iff_continuousAt_domRestrict g ho).mpr (hg.continuous.continuousAt))
  obtain ⟨T,ht,hto,hbt⟩ := mem_nhds_iff.mp
    (inter_mem (O.isOpen.mem_nhds ho) (cg (L.isOpen.mem_nhds (show g b ∈ L by rwa [gb]))))
  obtain ⟨W,hw,hbw,h1,h2,h3⟩ := hm ⟨T,hto⟩ hbt (by
    intro y hy'
    rw [memP y (ht hy').1,Function.comp_apply,Function.comp_apply,gb]
    have c : ContinuousAt φ (g y) := hN (show g y ∈ L from (ht hy').2).2
    refine ⟨fun a => lt_of_not_ge (interior_subset a),fun a => ?_⟩
    exact mem_interior_iff_mem_nhds.mpr
      ((c.eventually (gt_mem_nhds a)).mono fun z hz => not_le.mpr hz))
  have wo : W ≤ O := fun t h => (ht (hw h)).1
  have wl : ∀ t ∈ W, g t ∈ L := fun t h => (ht (hw h)).2
  obtain ⟨S,hs,he⟩ := hg.isInducing.isOpen_iff.mp (W.isOpen.preimage
    (continuous_subtype_val : Continuous (fun z : O => z.val)))
  have iff (t : B) (tO : t ∈ O) : g t ∈ S ↔ t ∈ W :=
    Set.ext_iff.mp he ⟨t,tO⟩
  let J : Opens X := L ⊓ ⟨S,hs⟩
  have hj : x ∈ J := ⟨hl,by change x ∈ S; rw [← gb]; exact (iff b ho).mpr hbw⟩
  let j : W → O := fun t => ⟨t,wo t.property⟩
  have ej : IsEmbedding j := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal
  have ge : IsEmbedding (fun t : W => g t) := hg.comp ej
  let i : sub (X := Space B) W ⟶ sub J := TopCat.ofHom
    ⟨fun t => ⟨g t,wl t t.property,(iff t (wo t.property)).mpr t.property⟩,
      ge.continuous.subtype_mk _⟩
  have ran : ∀ z : sub J, z ∈ Set.range i ↔ z.val ∈ Y := by
    intro z
    rw [hr z.val z.property.1.1.2]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,wo t.property,rfl⟩
    · rintro ⟨t,ht,e⟩
      exact ⟨⟨t,(iff t ht).mp (by rw [e]; exact z.property.2)⟩,Subtype.ext e⟩
  have ei : IsClosedEmbedding i := by
    refine ⟨(IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp ge,?_⟩
    rw [show Set.range i = (fun z : sub J => z.val) ⁻¹' Y from Set.ext ran]
    exact hy.preimage continuous_subtype_val
  refine ⟨J,fun _ hz => hz.1.1.1,hj,transfer (shrink h (fun _ hz => hz.1.1.2))
    M W i ei ran P (fun t => (memP t.val (wo t.property)).symm) h1 h2 h3⟩

lemma offY {Y : Set X} (hy : IsClosed Y) {U : Opens X} (h : constantOn F Y U V)
    {x : X} (hu : x ∈ U) (hx : x ∉ Y) (Z : Set X) (q : ℤ) :
    IsZero (MicroSpec.sheafLocalCohomology F Z x q) := by
  apply zeroNear (U := U ⊓ ⟨Yᶜ,hy.isOpen_compl⟩) x ⟨hu,hx⟩ _ Z q
  obtain ⟨val,inj,_⟩ := h
  intro A ha
  constructor
  intro s t
  apply inj A (ha.trans inf_le_left)
  funext z
  exact ((ha z.property.1).2 z.property.2).elim

end

section
variable {X Y : TopCat.{u}} {F : VectorSheaf X}

open Topology
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
  {e : OpenPartialHomeomorph X E} {x : X}

def frame (e : OpenPartialHomeomorph X E) (v : E) (x : X) :
    TangentSpace 𝓘(ℝ,E) x :=
  mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e x) v

lemma frameCont (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X)
    (hx : x ∈ e.source) (v : E) :
    ContinuousAt (fun z => (⟨z,frame e v z⟩ : TangentBundle 𝓘(ℝ,E) X)) x := by
  let a := fun z => (⟨e z,v⟩ : TangentBundle 𝓘(ℝ,E) E)
  have ha : ContinuousAt a x := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E)).symm.continuous.continuousAt.comp
    (show ContinuousAt (fun z => ((e z,v) : ModelProd E E)) x from
      (e.continuousAt hx).prodMk continuousAt_const)
  have hs := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
  have ht := (hs.continuousAt_tangentMap (x₀ := a x) (by simp)).comp ha
  apply ht.congr
  filter_upwards [e.open_source.mem_nhds hx] with z hz
  exact Bundle.TotalSpace.ext (e.left_inv hz) HEq.rfl

lemma pairCont (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X)
    {p : MicroSpec.Cotangent E X} (hx : p.proj ∈ e.source) (v : E) :
    ContinuousAt (fun q : MicroSpec.Cotangent E X => (q.snd (frame e v q.proj) : ℝ)) p := by
  let b := fun q : MicroSpec.Cotangent E X => q.proj
  have hb : Continuous b := FiberBundle.continuous_proj _ _
  have hv := (frameCont he hx v).comp (hb.continuousAt (x := p))
  have h := ContinuousAt.clm_bundle_apply (b := b)
    (E₁ := fun z : X => TangentSpace 𝓘(ℝ,E) z)
    (E₂ := Bundle.Trivial X ℝ) (F₁ := E) (F₂ := ℝ) (𝕜 := ℝ)
    (ϕ := fun q => q.snd) (v := fun q => frame e v q.proj)
    (x := p) continuousAt_id hv
  exact continuous_snd.continuousAt.comp ((Bundle.Trivial.homeomorphProd X ℝ).continuous.continuousAt.comp h)

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma atlasDiff (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X) :
    e.MDifferentiable 𝓘(ℝ,E) 𝓘(ℝ,E) :=
  ⟨fun _ h => ((contMDiffAt_of_mem_maximalAtlas he h).mdifferentiableAt (by simp)).mdifferentiableWithinAt,
   fun _ h => ((contMDiffAt_symm_of_mem_maximalAtlas he h).mdifferentiableAt (by simp)).mdifferentiableWithinAt⟩

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma frame_surj (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X) (hx : x ∈ e.source)
    (u : TangentSpace 𝓘(ℝ,E) x) :
    frame e (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x u) x = u :=
  congrArg (fun L => L u) ((atlasDiff he).symm_comp_deriv hx)

/-- An annihilator of the coordinate tangent subspace is the differential of a function linear in the chart and zero along the submanifold. -/
lemma normalOfFrame {Y : Set X} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X)
    (hx : x ∈ e.source) (hy : x ∈ Y) (P : Submodule ℝ E)
    (hp : ∀ z ∈ e.source, z ∈ Y ↔ e z - e x ∈ P)
    (ξ : TangentSpace 𝓘(ℝ,E) x →L[ℝ] Bundle.Trivial X ℝ x)
    (hξ : ∀ v : P, ξ (frame e v.val x) = 0) :
    (⟨x,ξ⟩ : MicroSpec.Cotangent E X) ∈ conormal E Y := by
  let L : E →L[ℝ] ℝ := ξ.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm (e x))
  let f : E → ℝ := fun y => L (y - e x)
  have hf : ContDiff ℝ ∞ f := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hmf := contMDiffAt_iff_contDiffAt.mpr (hf.contDiffAt (x := e x))
  have he' := contMDiffAt_of_mem_maximalAtlas he hx
  refine ⟨hy,f ∘ e,hmf.comp x he',?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds hx] with z hz h
    exact hξ ⟨_,(hp z hz).mp h⟩
  · change mfderiv _ _ (f ∘ e) x = ξ
    rw [mfderiv_comp x (hmf.mdifferentiableAt (by simp)) (he'.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    have df : fderiv ℝ f (e x) = L := by
      exact (L.hasFDerivAt.comp (e x) ((hasFDerivAt_id _).sub_const (e x))).fderiv
    rw [df]
    ext u
    exact congrArg ξ (frame_surj he hx u)

variable [FiniteDimensional ℝ E] [EnoughInjectives (VectorSheaf X)]
  {V : Type u} [AddCommGroup V] [Module ℂ V]

lemma paramTest {Y : Set X} (hy : IsClosed Y) {U : Opens X} (h : constantOn F Y U V)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X) (hx : x ∈ e.source) (hu : x ∈ U)
    (P : Submodule ℝ E) (hp : ∀ z ∈ e.source, z ∈ Y ↔ e z - e x ∈ P)
    (φ : X → ℝ) (hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 φ x)
    (v : P) (hn : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) φ x (frame e v.val x) ≠ 0)
    (q : ℤ) : IsZero (MicroSpec.sheafLocalCohomology F {y | φ x ≤ φ y} x q) := by
  let a : P → E := fun t => t.val + e x
  have ae : IsEmbedding a := (Homeomorph.addRight (e x)).isEmbedding.comp
    (show IsEmbedding (fun t : P => t.val) from IsEmbedding.subtypeVal)
  have az : a 0 = e x := zero_add _
  let O : Opens P := ⟨a ⁻¹' e.target,e.open_target.preimage ae.continuous⟩
  have h0 : (0 : P) ∈ O := show a 0 ∈ e.target by rw [az]; exact e.map_source hx
  let g := e.symm ∘ a
  have gz : g 0 = x := by rw [show g 0 = e.symm (a 0) from rfl,az,e.left_inv hx]
  let J : Opens X := U ⊓ ⟨e.source,e.open_source⟩
  refine onParam hy (shrink h (show J ≤ U from inf_le_left)) ⟨hu,hx⟩ g 0 gz O h0 ?_ ?_
    φ ?_ ?_ ?_ q
  · let i : O → e.target := fun t => ⟨a t,t.property⟩
    have hi : IsEmbedding i := (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
      (ae.comp IsEmbedding.subtypeVal)
    exact e.symm.isOpenEmbedding_restrict.isEmbedding.comp hi
  · intro z hz
    rw [hp z hz.2]
    constructor
    · intro hm
      let w : P := ⟨_,hm⟩
      have ew : a w = e z := sub_add_cancel _ _
      exact ⟨w,show a w ∈ e.target by rw [ew]; exact e.map_source hz.2,
        show e.symm (a w) = z by rw [ew,e.left_inv hz.2]⟩
    · rintro ⟨t,ht,rfl⟩
      change e (e.symm (a t)) - e x ∈ P
      rw [e.right_inv ht, show a t - e x = t.val from add_sub_cancel_right _ _]
      exact t.property
  · exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf).mono fun _ h' => h'.continuousAt
  · have hφ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 1 φ (g 0) := gz.symm ▸ hf
    have ha : ContDiffAt ℝ 1 a 0 := P.subtypeL.contDiff.contDiffAt.add contDiffAt_const
    have hs := (contMDiffAt_symm_of_mem_maximalAtlas he (show a 0 ∈ e.target from h0)).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
    exact contMDiffAt_iff_contDiffAt.mp (hφ.comp 0 (hs.comp 0 (contMDiffAt_iff_contDiffAt.mpr ha)))
  · have hs := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source hx)
    have dφ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) φ (e.symm (e x)) := by
      rw [e.left_inv hx]; exact hf.mdifferentiableAt one_ne_zero
    have df := mfderiv_comp (e x) dφ (hs.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at df
    have da : HasFDerivAt a P.subtypeL 0 := P.subtypeL.hasFDerivAt.add_const (e x)
    have dc : DifferentiableAt ℝ (φ ∘ e.symm) (a 0) := by
      rw [az,← mdifferentiableAt_iff_differentiableAt]
      exact dφ.comp _ (hs.mdifferentiableAt (by simp))
    change fderiv ℝ ((φ ∘ e.symm) ∘ a) 0 ≠ 0
    rw [fderiv_comp _ dc da.differentiableAt,da.fderiv,az]
    intro eq
    have ee : fderiv ℝ (φ ∘ e.symm) (e x) v.val = 0 :=
      DFunLike.congr_fun eq v
    have vv := DFunLike.congr_fun df v.val
    apply hn
    exact (congrArg (fun z : X => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) φ z (frame e v.val x) : ℝ))
      (e.left_inv hx).symm).trans (vv.symm.trans ee)

/-- A nonzero tangential pairing persists on an open neighborhood in the cotangent bundle. -/
lemma exclude {Y : Set X} (hy : IsClosed Y) {U : Opens X} (h : constantOn F Y U V)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X) (hx : x ∈ e.source) (hu : x ∈ U)
    (P : Submodule ℝ E) (hp : ∀ z ∈ e.source, z ∈ Y ↔ e z - e x ∈ P)
    (ξ : TangentSpace 𝓘(ℝ,E) x →L[ℝ] Bundle.Trivial X ℝ x)
    (v : P) (hn : ξ (frame e v.val x) ≠ 0) :
    (⟨x,ξ⟩ : MicroSpec.Cotangent E X) ∉ MicroSpec.sheafMicrosupport E F := by
  let p : MicroSpec.Cotangent E X := ⟨x,ξ⟩
  have hb : Continuous (fun q : MicroSpec.Cotangent E X => q.proj) :=
    FiberBundle.continuous_proj _ _
  have nh : ∀ᶠ q : MicroSpec.Cotangent E X in 𝓝 p, q.proj ∈ e.source ∧ q.proj ∈ U ∧
      (q.snd (frame e v.val q.proj) : ℝ) ≠ 0 := by
    exact ((hb.continuousAt (x := p)).eventually (e.open_source.eventually_mem hx)).and
      (((hb.continuousAt (x := p)).eventually (U.isOpen.eventually_mem hu)).and
      ((pairCont he (p := p) hx v.val).eventually (isOpen_ne.eventually_mem hn)))
  obtain ⟨W,hw,ho,hpw⟩ := mem_nhds_iff.mp nh
  intro hm
  apply hm
  refine ⟨W,ho,hpw,?_⟩
  intro z φ hf hh q
  obtain ⟨hz,hzu,hn'⟩ := hw hh
  by_cases hyz : z ∈ Y
  · apply paramTest hy h he hz hzu P _ φ hf v hn' q
    intro y hye
    rw [hp y hye,show e y - e z = e y - e x - (e z - e x) by abel]
    exact (P.sub_mem_iff_left ((hp z hz).mp hyz)).symm
  · exact offY hy h hzu hyz _ q

omit [FiniteDimensional ℝ E] in
lemma excludeAboveZero {U : Opens X} (p : MicroSpec.Cotangent E X) (hu : p.proj ∈ U)
    (h : ∀ z ∈ U, ∀ Z : Set X, ∀ q : ℤ, IsZero (MicroSpec.sheafLocalCohomology F Z z q)) :
    p ∉ MicroSpec.sheafMicrosupport E F := by
  have hb : Continuous (fun q : MicroSpec.Cotangent E X => q.proj) :=
    FiberBundle.continuous_proj _ _
  exact fun hm => hm ⟨_,U.isOpen.preimage hb,hu,fun z _ _ hz q => h z hz _ q⟩

end

end LocalPair
open LocalPair

/-- Microsupport of the constant complex sheaf on a closed smooth submanifold extended by zero. -/
theorem closedSS : ConormalSpec.closedSS.{u} := by
  intro X _ E _ _ _ _ _ Y hy hs F h
  refine Set.Subset.antisymm ?_ (conormal_subset E h)
  rintro ⟨x,ξ⟩ hm
  by_cases hx : x ∈ Y
  · obtain ⟨e,he,heX,P,hP⟩ := hs x hx
    apply normalOfFrame he heX hx P hP ξ
    intro v
    by_contra hn
    exact exclude hy h he heX (by simp) P hP ξ v hn hm
  · exact (excludeAboveZero (U := ⟨Yᶜ,hy.isOpen_compl⟩) (F := F) ⟨x,ξ⟩ hx
      (fun _ hz => offY hy h (by simp) hz) hm).elim

/-- Microsupport of a locally constant sheaf with arbitrary complex fibers, including zero fibers. -/
theorem localSystemSS : ConormalSpec.localSystemSS.{u} := by
  intro X _ E _ _ _ _ _ F h
  refine Set.Subset.antisymm ?_ (zero_subset E h)
  rintro ⟨x,ξ⟩ hm
  obtain ⟨U,hu,V,_,_,hc⟩ := h x
  have ht : Nontrivial V := by
    by_contra hn
    have : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
    obtain ⟨val,inj,_⟩ := hc
    exact excludeAboveZero (F := F) (E := E) ⟨x,ξ⟩ hu (fun z hz => zeroNear z hz
      (fun A ha => (inj A ha).subsingleton)) hm
  refine ⟨nonzeroLocal hc hu (Set.mem_univ x),?_⟩
  let e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source E x
  change ξ = 0
  ext w
  let v : (⊤ : Submodule ℝ E) := ⟨mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e x w,trivial⟩
  have hv : ξ (frame e v.val x) = 0 := by
    by_contra hn
    exact exclude isClosed_univ hc he hx hu ⊤ (by simp) ξ v hn hm
  exact (congrArg ξ (frame_surj he hx w)).symm.trans hv

end JointExpansions.AN19
