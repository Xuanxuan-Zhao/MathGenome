import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DifferentialChernClassConstruction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialChernClassInterface
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open _root_.SchemeFoundations.LineBundleSpecs (restrictSection)
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open SchemeFoundations.DifferentialChernClassInterface (dlogRules)
local notation "dlog" => SchemeFoundations.DifferentialChernClassInterface.dlog

universe u

noncomputable section

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses

variable {X S : Scheme.{u}}

/-- Restriction on structure-sheaf units. -/
def restrictUnit {V W : X.Opens} (h : V ≤ W) (g : Γ(X, W)ˣ) : Γ(X, V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom g

private lemma dlog_one (p : X ⟶ S) (W : X.Opens) : dlog p W 1 = 0 :=
  (dlogRules p).2.1 W

private lemma dlog_mul (p : X ⟶ S) (W : X.Opens) (g h : Γ(X, W)ˣ) :
    dlog p W (g * h) = dlog p W g + dlog p W h :=
  (dlogRules p).1 W g h

private lemma dlog_restrict (p : X ⟶ S) {V W : X.Opens} (h : V ≤ W)
    (g : Γ(X, W)ˣ) :
    restrictSection (homOfLE h) (dlog p W g) = dlog p V (restrictUnit h g) :=
  (dlogRules p).2.2.2 h g

open _root_.SchemeFoundations.LineBundleSpecs (LineBundle Section sectionMap)
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

section Frames

variable {M : X.Modules} {U V W : X.Opens}

/-- Restriction expressed using inclusion inequalities. -/
def res (F : X.Modules) (h : V ≤ U) : Γ(F, U) →+ Γ(F, V) :=
  (F.presheaf.map (homOfLE h).op).hom

private def resRing (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private lemma res_comp {T : X.Opens} (F : X.Modules) (h : W ≤ V) (i : V ≤ T)
    (s : Γ(F, T)) : res F h (res F i s) = res F (h.trans i) s := by
  change F.presheaf.map (homOfLE h).op (F.presheaf.map (homOfLE i).op s) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private lemma res_refl (F : X.Modules) (s : Γ(F, U)) : res F le_rfl s = s := by
  change F.presheaf.map (𝟙 (op U)) s = s
  simp

private lemma res_smul (h : V ≤ U) (a : Γ(X, U)) (s : Γ(M, U)) :
    res M h (a • s) = resRing h a • res M h s :=
  M.val.map_smul (homOfLE h).op a s

private lemma frameScalar_injective {s : Γ(M, U)} (hs : IsIso (sectionMap s)) (h : W ≤ U) :
    Function.Injective (fun a : Γ(X, W) ↦ a • res M h s) :=
  ((isIso_sectionMap_iff s).mp hs W h).injective

private lemma frameScalar_surjective {s : Γ(M, U)} (hs : IsIso (sectionMap s)) (h : W ≤ U) :
    Function.Surjective (fun a : Γ(X, W) ↦ a • res M h s) :=
  ((isIso_sectionMap_iff s).mp hs W h).surjective

theorem existsUnique_transitionUnit {s : Γ(M, U)} {t : Γ(M, V)}
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t)) (hu : W ≤ U) (hv : W ≤ V) :
    ∃! g : (Γ(X, W))ˣ, res M hv t = (g : Γ(X, W)) • res M hu s := by
  obtain ⟨a, ha⟩ := frameScalar_surjective hs hu (res M hv t)
  obtain ⟨b, hb⟩ := frameScalar_surjective ht hv (res M hu s)
  change a • res M hu s = res M hv t at ha
  change b • res M hv t = res M hu s at hb
  have hab : b * a = 1 := frameScalar_injective hs hu (by
    change (b * a) • res M hu s = (1 : Γ(X, W)) • res M hu s
    rw [mul_smul, ha, hb, one_smul])
  let g : (Γ(X, W))ˣ := ⟨a, b, by rw [mul_comm, hab], hab⟩
  refine ⟨g, ha.symm, fun c hc ↦ Units.ext ?_⟩
  exact frameScalar_injective hs hu (hc.symm.trans ha.symm)

private def frameChange {s : Γ(M, U)} {t : Γ(M, V)}
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t)) (hu : W ≤ U) (hv : W ≤ V) :
    (Γ(X, W))ˣ :=
  Classical.choose (existsUnique_transitionUnit hs ht hu hv)

private lemma frameChange_spec {s : Γ(M, U)} {t : Γ(M, V)}
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t)) (hu : W ≤ U) (hv : W ≤ V) :
    res M hv t = (frameChange hs ht hu hv : Γ(X, W)) • res M hu s :=
  (Classical.choose_spec (existsUnique_transitionUnit hs ht hu hv)).1

theorem finiteAffineFrames [CompactSpace X] (L : LineBundle X) :
    ∃ (J : Type u) (_ : Fintype J), Nonempty (AffineFrames L.val J) := by
  classical
  have hloc (x : X) : ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∃ s : Γ(L.val, U), IsIso (sectionMap s) := by
    obtain ⟨V, hx, ⟨e⟩⟩ := L.property x
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
    let eU := SchemeFoundations.LineBundles.restrictFrame hUV e
    let s := (SchemeFoundations.LineBundles.sectionEquiv L.val U).symm eU.inv
    refine ⟨U, hxU, hU, s, ?_⟩
    change IsIso (SchemeFoundations.LineBundles.sectionEquiv L.val U s)
    rw [Equiv.apply_symm_apply]
    infer_instance
  choose U hx ha s hs using hloc
  have hcover : (Set.univ : Set X) ⊆ ⋃ x, (U x : Set X) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ (U x : Set X)) (fun x ↦ (U x).2) hcover
  refine ⟨I, inferInstance, ⟨{
    opens := fun i ↦ U i
    cover := ?_
    isAffine := fun i ↦ ha i
    frame := fun i ↦ s i
    isFrame := fun i ↦ hs i
    transition := fun i j ↦ frameChange (hs i) (hs j) inf_le_left inf_le_right
    transition_eq := fun i j ↦ frameChange_spec (hs i) (hs j) inf_le_left inf_le_right }⟩⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hI (Set.mem_univ x))
  obtain ⟨hyI, hxy⟩ := Set.mem_iUnion.mp hy
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hyI⟩, hxy⟩

variable {J : Type u} (T : AffineFrames M J)

theorem transition_cocycle (a b c : J) {W : X.Opens}
    (ha : W ≤ T.opens a) (hb : W ≤ T.opens b) (hc : W ≤ T.opens c) :
    restrictUnit (le_inf ha hb) (T.transition a b) *
      restrictUnit (le_inf hb hc) (T.transition b c) =
    restrictUnit (le_inf ha hc) (T.transition a c) := by
  have h (i j : J) (hi : W ≤ T.opens i) (hj : W ≤ T.opens j) :
      res M hj (T.frame j) =
        resRing (le_inf hi hj) (T.transition i j) • res M hi (T.frame i) := by
    have hh := congrArg (res M (le_inf hi hj)) (T.transition_eq i j)
    change res M _ (res M inf_le_right _) = res M _ (_ • res M inf_le_left _) at hh
    simpa only [res_smul, res_comp] using hh
  apply Units.ext
  apply frameScalar_injective (T.isFrame a) ha
  change (resRing (le_inf ha hb) (T.transition a b) *
      resRing (le_inf hb hc) (T.transition b c)) • res M ha (T.frame a) =
    resRing (le_inf ha hc) (T.transition a c) • res M ha (T.frame a)
  rw [mul_comm, mul_smul, ← h a b ha hb, ← h b c hb hc, ← h a c ha hc]

theorem dlog_transition_cocycle (p : X ⟶ S) (a b c : J) {W : X.Opens}
    (ha : W ≤ T.opens a) (hb : W ≤ T.opens b) (hc : W ≤ T.opens c) :
    res (relativeDifferentials p) (le_inf ha hb) (dlog p _ (T.transition a b)) +
      res (relativeDifferentials p) (le_inf hb hc) (dlog p _ (T.transition b c)) =
    res (relativeDifferentials p) (le_inf ha hc) (dlog p _ (T.transition a c)) := by
  change restrictSection _ (dlog p _ (T.transition a b)) +
    restrictSection _ (dlog p _ (T.transition b c)) =
    restrictSection _ (dlog p _ (T.transition a c))
  rw [dlog_restrict, dlog_restrict, dlog_restrict, ← dlog_mul,
    transition_cocycle T a b c ha hb hc]

end Frames

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open HomologicalComplex

open private sheafCech_d_apply resolutionRow_exact_succ
  cochainFamily cochainFamily_diff singletonTuple tupleOpen_singleton
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

section OrderedCocycles

variable {k : Type u} [Field k] {X : Scheme.{u}} {J : Type u} [LinearOrder J]
  (p : X ⟶ base k) (U : J → X.Opens)

local notation "P" => Over.mk p

/-- The degree-one ordered cochain of a family on pairwise intersections. -/
def pairCochain (F : X.Modules) (z : ∀ a b, Γ(F, U a ⊓ U b)) :
    (SheafCech (X := P) U F).X 1 :=
  fun e ↦ res F (le_inf (iInf_le _ 0) (iInf_le _ 1)) (z (e 0) (e 1))

/-- A class represented by a prescribed ordered pair cochain in a normalized
comparison. This also applies to cochains that do not come from frames. -/
def PairRepresents (z : ∀ a b, Γ(relativeDifferentials p, U a ⊓ U b)) (c : HOne p) : Prop :=
  let K := differentialCech p U
  let a := pairCochain p U (relativeDifferentials p) z
  ∃ (ha : K.d 1 2 a = 0) (e : DifferentialComparison p U),
    IsDifferentialComparison p U e ∧
      (e 1).hom c = K.homologyπ 1 (K.cyclesMk a 2
        ((ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2)) ha)

private lemma pairCochain_closed (F : X.Modules) (z : ∀ a b, Γ(F, U a ⊓ U b))
    (hz : ∀ a b c (W : X.Opens) (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c),
      res F (le_inf ha hb) (z a b) + res F (le_inf hb hc) (z b c) =
        res F (le_inf ha hc) (z a c)) :
    (SheafCech (X := P) U F).d 1 2 (pairCochain p U F z) = 0 := by
  rw [sheafCech_d_apply]
  funext e
  let W := tupleOpen U e
  let h (i : Fin 3) : W ≤ U (e i) := iInf_le _ i
  have hw := hz (e 0) (e 1) (e 2) W (h 0) (h 1) (h 2)
  let face := LinearAlgebraicGroups.Specs.OrderedCechInjectiveRows.face e
  change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
    res F (LinearAlgebraicGroups.Specs.OrderedCechInjectiveRows.tupleOpen_le_face U e i)
      (pairCochain p U F z (face i))) = (0 : Γ(F, W))
  rw [Fin.sum_univ_three]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_zsmul,
    neg_one_zsmul, neg_one_sq]
  change res F _ (res F _ (z (e 1) (e 2))) +
    -res F _ (res F _ (z (e 0) (e 2))) +
    res F _ (res F _ (z (e 0) (e 1))) = 0
  erw [res_comp, res_comp, res_comp]
  let a := res F (le_inf (h 0) (h 1)) (z (e 0) (e 1))
  let b := res F (le_inf (h 1) (h 2)) (z (e 1) (e 2))
  let c := res F (le_inf (h 0) (h 2)) (z (e 0) (e 2))
  change b + -c + a = 0
  rw [show c = a + b from hw.symm]
  abel

variable (L : X.Modules) (T : AffineFrames L J)

/-- The logarithmic differentials of transition functions are closed
in the ordered Čech complex used to compute sheaf cohomology. -/
theorem dlog_cech_cocycle :
    (SheafCech (X := P) T.opens (relativeDifferentials p)).d 1 2
      (pairCochain p T.opens (relativeDifferentials p) (fun a b ↦ dlog p _ (T.transition a b))) =
      0 := by
  apply pairCochain_closed
  intro a b c W ha hb hc
  exact dlog_transition_cocycle T p a b c ha hb hc

end OrderedCocycles

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open HomologicalComplex

open private resolutionRow_exact_succ cochainFamily cochainFamily_diff
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

section LocalPrimitives

variable {k : Type u} [Field k] {X : Scheme.{u}} {J : Type u}
  (p : X ⟶ base k) (U : J → X.Opens) (F : X.Modules)

local notation "P" => Over.mk p

private lemma res_app {A B : X.Modules} (f : A ⟶ B) {U V : X.Opens}
    (h : V ≤ U) (s : Γ(A, U)) :
    res B h (f.app U s) = f.app V (res A h s) :=
  (PresheafOfModules.naturality_apply f.val (homOfLE h).op s).symm

/-- All-pairs cocycle condition, including restrictions to arbitrary common subopens. -/
def PairCocycle (z : ∀ a b, Γ(F, U a ⊓ U b)) : Prop :=
  ∀ a b c (W : X.Opens) (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c),
    res F (le_inf ha hb) (z a b) + res F (le_inf hb hc) (z b c) =
      res F (le_inf ha hc) (z a c)

lemma PairCocycle.diagonal {z : ∀ a b, Γ(F, U a ⊓ U b)}
    (hz : PairCocycle U F z) (a : J) (W : X.Opens) (h : W ≤ U a) :
    res F (le_inf h h) (z a a) = 0 := by
  have h' := hz a a a W h h h
  exact add_left_cancel (h'.trans (add_zero _).symm)

lemma PairCocycle.antisymm {z : ∀ a b, Γ(F, U a ⊓ U b)}
    (hz : PairCocycle U F z) (a b : J) (W : X.Opens) (ha : W ≤ U a) (hb : W ≤ U b) :
    res F (le_inf hb ha) (z b a) = -res F (le_inf ha hb) (z a b) := by
  have hh := hz a b a W ha hb ha
  rw [PairCocycle.diagonal U F hz a W ha] at hh
  exact eq_neg_of_add_eq_zero_right hh

variable [LinearOrder J] [Fintype J]

include p in
/-- For an injective coefficient of the resolution, the image of the
Čech 1-cocycle is a coboundary. These local primitives use the sign that
places their global differential in the same total cohomology class. -/
theorem exists_localPrimitives (hU : (⨆ i, U i) = ⊤) (I : InjectiveResolution F)
    (z : ∀ a b, Γ(F, U a ⊓ U b)) (hz : PairCocycle U F z) :
    ∃ s : ∀ a, Γ(I.cocomplex.X 0, U a), ∀ a b,
      res (I.cocomplex.X 0) inf_le_left (s a) - res (I.cocomplex.X 0) inf_le_right (s b) =
        (I.ι.f 0).app (U a ⊓ U b) (z a b) := by
  let E := I.cocomplex.X 0
  let η : F ⟶ E := I.ι.f 0
  let K := SheafCech (X := P) U E
  let c : K.X 1 := pairCochain p U E (fun a b ↦ η.app _ (z a b))
  have hc : K.d 1 2 c = 0 := by
    apply pairCochain_closed
    intro a b d W ha hb hd
    rw [res_app, res_app, res_app, ← map_add, hz a b d W ha hb hd]
  have hK := resolutionRow_exact_succ (X := P) U hU E (I.injective 0) 0
  have he := (exactAt_iff' K 0 1 2
    ((ComplexShape.up ℕ).prev_eq' (by rfl : (ComplexShape.up ℕ).Rel 0 1))
    ((ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2))).mp hK
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp he c hc
  let s (a : J) : Γ(E, U a) := -cochainFamily P U E v a
  refine ⟨s, ?_⟩
  change ∀ a b, res E inf_le_left (s a) - res E inf_le_right (s b) =
    η.app (U a ⊓ U b) (z a b)
  have hlt (a b : J) (hab : a < b) :
      res E inf_le_left (s a) - res E inf_le_right (s b) = η.app (U a ⊓ U b) (z a b) := by
    let e : Fin 2 ↪o J := OrderEmbedding.ofStrictMono ![a,b] (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro l
      have : l = 0 := Subsingleton.elim _ _
      subst l
      exact hab)
    let W := tupleOpen U e
    have ha : W ≤ U a := iInf_le _ (0 : Fin 2)
    have hb : W ≤ U b := iInf_le _ (1 : Fin 2)
    have hW : U a ⊓ U b ≤ W := by
      refine le_iInf fun j ↦ ?_
      fin_cases j
      · exact inf_le_left
      · exact inf_le_right
    have h := congrFun hv e
    change K.d 0 1 v e = c e at h
    rw [cochainFamily_diff] at h
    change res E hb (cochainFamily P U E v b) - res E ha (cochainFamily P U E v a) =
      res E (le_inf ha hb) (η.app (U a ⊓ U b) (z a b)) at h
    have hh := congrArg (res E hW) h
    rw [map_sub, res_comp, res_comp, res_comp, res_refl] at hh
    change _ = η.app _ (z a b)
    simp only [s, map_neg, neg_sub_neg]
    exact hh
  intro a b
  rcases lt_trichotomy a b with h | rfl | h
  · exact hlt a b h
  · rw [sub_self]
    have hh := PairCocycle.diagonal U F hz a (U a ⊓ U a) inf_le_left
    have hz' : z a a = 0 := by simpa [res] using hh
    rw [hz', map_zero]
  · let hW : U a ⊓ U b ≤ U b ⊓ U a := le_inf inf_le_right inf_le_left
    have hh := congrArg (res E hW) (hlt b a h)
    rw [map_sub, res_comp, res_comp, res_app] at hh
    have ho := PairCocycle.antisymm U F hz a b (U a ⊓ U b) inf_le_left inf_le_right
    change res E inf_le_right (s b) - res E inf_le_left (s a) =
      η.app (U a ⊓ U b) (res F hW (z b a)) at hh
    rw [ho, res_refl] at hh
    exact neg_injective ((neg_sub _ _).trans (hh.trans (map_neg _ _)))

end LocalPrimitives

end SchemeFoundations.DifferentialChernClassConstruction
namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open HomologicalComplex

section CechClass

variable {k : Type u} [Field k] {X : Scheme.{u}} {J : Type u} [LinearOrder J] [Fintype J]
  (p : X ⟶ base k) [IsSeparated p]

set_option backward.isDefEq.respectTransparency false in
/-- For each affine trivialization the logarithmic cocycle defines a class in
the specified derived Zariski cohomology. -/
theorem exists_coverChernClass (L : X.Modules) (T : AffineFrames L J) :
    ∃ x : HOne p, PairRepresents p T.opens (fun a b ↦ dlog p _ (T.transition a b)) x := by
  let F := relativeDifferentials p
  let K := (orderedCechValue p T.opens).obj F
  let z := pairCochain p T.opens F (fun a b ↦ dlog p _ (T.transition a b))
  have hz : K.d 1 2 z = 0 := dlog_cech_cocycle p L T
  have hF : F.IsQuasicoherent := SchemeFoundations.QuasiCoherentDifferentials.quasicoherent p
  obtain ⟨comparison, _, hcomparison⟩ :=
    SchemeFoundations.AffineCoverCohomology.separatedCoverComparison p T.opens T.cover T.isAffine
  let e := comparison F hF
  let e₁ := e 1
  let x : K.homology 1 :=
    K.homologyπ 1 (K.cyclesMk z 2 ((ComplexShape.up ℕ).next_eq' (by decide)) hz)
  refine ⟨e₁.inv x, hz, e, hcomparison F hF, ?_⟩
  exact ConcreteCategory.congr_hom e₁.inv_hom_id x

end CechClass

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses

section Glue

variable {X : Scheme.{u}} {J : Type u} (U : J → X.Opens) (F : X.Modules)

/-- The differential of local primitives glues to a global degree-one cycle. -/
theorem glueDifferentials (hU : (⨆ i, U i) = ⊤) (I : InjectiveResolution F)
    (z : ∀ a b, Γ(F, U a ⊓ U b)) (s : ∀ a, Γ(I.cocomplex.X 0, U a))
    (hs : ∀ a b, res (I.cocomplex.X 0) inf_le_left (s a) -
        res (I.cocomplex.X 0) inf_le_right (s b) =
      (I.ι.f 0).app (U a ⊓ U b) (z a b)) :
    ∃ x : Γ(I.cocomplex.X 1, ⊤),
      (∀ a, res (I.cocomplex.X 1) le_top x = (I.cocomplex.d 0 1).app (U a) (s a)) ∧
      (I.cocomplex.d 1 2).app ⊤ x = 0 := by
  let A : TopCat.Sheaf AddCommGrpCat X.carrier :=
    ⟨(I.cocomplex.X 1).presheaf, (I.cocomplex.X 1).isSheaf⟩
  let t (a : J) : Γ(I.cocomplex.X 1, U a) := (I.cocomplex.d 0 1).app (U a) (s a)
  have ht : TopCat.Presheaf.IsCompatible A.obj U t := by
    intro a b
    change res (I.cocomplex.X 1) inf_le_left (t a) =
      res (I.cocomplex.X 1) inf_le_right (t b)
    dsimp only [t]
    rw [res_app, res_app, ← sub_eq_zero, ← map_sub, hs]
    let η : F ⟶ I.cocomplex.X 0 := I.ι.f 0
    change (I.cocomplex.d 0 1).app _ (η.app _ (z a b)) = 0
    have hh : η ≫ I.cocomplex.d 0 1 = 0 := I.ι_f_zero_comp_complex_d
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hh,
      Scheme.Modules.Hom.zero_app]
    rfl
  obtain ⟨x, hx, _⟩ := A.existsUnique_gluing' U ⊤ (fun a ↦ (U a).leTop) hU.ge t ht
  have hx' (a : J) : res (I.cocomplex.X 1) le_top x = t a := hx a
  refine ⟨x, hx', ?_⟩
  let B : TopCat.Sheaf AddCommGrpCat X.carrier :=
    ⟨(I.cocomplex.X 2).presheaf, (I.cocomplex.X 2).isSheaf⟩
  apply B.eq_of_locally_eq' U ⊤ (fun a ↦ (U a).leTop) hU.ge
  intro a
  change res (I.cocomplex.X 2) le_top ((I.cocomplex.d 1 2).app ⊤ x) =
    res (I.cocomplex.X 2) le_top 0
  rw [res_app, hx', map_zero]
  change (I.cocomplex.d 1 2).app _ ((I.cocomplex.d 0 1).app _ (s a)) = 0
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, I.cocomplex.d_comp_d,
    Scheme.Modules.Hom.zero_app]
  rfl

end Glue

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open HomologicalComplex

section Choice

variable {k : Type u} [Field k] {X : Scheme.{u}} {J : Type u} [LinearOrder J]
  (p : X ⟶ base k) (U : J → X.Opens)

private lemma extend_map_eq_of_nonnegative
    {C : CochainComplex (ModuleCat.{u} k) ℕ} {T : CochainComplex (ModuleCat.{u} k) ℤ}
    {a b : C.extend intEmbedding ⟶ T} (h : ∀ q : ℕ, a.f (q : ℤ) = b.f (q : ℤ)) :
    a = b := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : 0 ≤ i
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact h q
  · exact (C.isZero_extend_X intEmbedding i (by
      intro n hn
      have : (n : ℤ) = i := by simpa [intEmbedding] using hn
      omega)).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- The comparison on an ordered cover is fixed by its resolution axes. -/
theorem comparison_unique {F : X.Modules} (I : InjectiveResolution F)
    {e e' : ∀ q : ℕ, (baseCohomologyValue p ⊤ q).obj F ≅
      ((orderedCechValue p U).obj F).homology q}
    (he : IsResolutionComparison p U I e) (he' : IsResolutionComparison p U I e') :
    ∀ q, e q = e' q := by
  obtain ⟨a, b, ha, hb, ha_f, hb_f, hc, _⟩ := he
  obtain ⟨a', b', _, _, ha_f', hb_f', hc', _⟩ := he'
  have ha_eq : a = a' :=
    extend_map_eq_of_nonnegative (fun q ↦ (ha_f q).trans (ha_f' q).symm)
  have hb_eq : b = b' :=
    extend_map_eq_of_nonnegative (fun q ↦ (hb_f q).trans (hb_f' q).symm)
  subst a'
  subst b'
  intro q
  have : QuasiIso b := hb
  let T := (orderedCechValue p U).obj F
  let ψ := (T.extendHomologyIso intEmbedding (by simp [intEmbedding] :
    intEmbedding.f q = (q : ℤ))).inv ≫ homologyMap b (q : ℤ)
  apply Iso.ext
  apply (cancel_mono ψ).mp
  exact (hc q).trans (hc' q).symm

set_option backward.isDefEq.respectTransparency false in
theorem represents_unique (z : ∀ a b, Γ(relativeDifferentials p, U a ⊓ U b))
    {x y : HOne p} (hx : PairRepresents p U z x) (hy : PairRepresents p U z y) :
    x = y := by
  let F := relativeDifferentials p
  let I := injectiveResolution F
  obtain ⟨_, e, he, hx⟩ := hx
  obtain ⟨_, e', he', hy⟩ := hy
  rw [← comparison_unique p U I (he I) (he' I) 1] at hy
  exact (ConcreteCategory.bijective_of_isIso
    (e 1).hom).injective (hx.trans hy.symm)

variable {M : X.Modules} (T : AffineFrames M J)

theorem dlog_pairCochain (t : Fin 2 ↪o J) :
    pairCochain p T.opens (relativeDifferentials p)
      (fun a b ↦ dlog p _ (T.transition a b)) t = dlog p _ (orderedTransition T t) :=
  dlog_restrict p _ _

set_option backward.isDefEq.respectTransparency false in
/-- A pair cochain representing a logarithmic transition class gives the
canonical representation for the frame cover. -/
theorem frameRepresents_of_pairRepresents {c : HOne p}
    (h : PairRepresents p T.opens (fun a b ↦ dlog p _ (T.transition a b)) c) :
    Represents p T c := by
  let K := differentialCech p T.opens
  let a := pairCochain p T.opens (relativeDifferentials p)
    (fun i j ↦ dlog p _ (T.transition i j))
  obtain ⟨(ha : K.d 1 2 a = 0), e, he, hc⟩ := h
  let n := (ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2)
  let z : K.cycles 1 := K.cyclesMk a 2 n ha
  have hz : K.iCycles 1 z = a := K.i_cyclesMk a 2 n ha
  refine ⟨z, fun t ↦ (congrFun hz t).trans (dlog_pairCochain p T t), ?_⟩
  intro e' he'
  rw [← comparison_unique p T.opens (injectiveResolution (relativeDifferentials p))
    (he _) (he' _) 1]
  exact hc

set_option backward.isDefEq.respectTransparency false in
/-- Read the canonical frame representation as a prescribed pair cochain
using a normalized comparison for the cover. -/
theorem pairRepresents_of_frameRepresents {c : HOne p}
    (e : DifferentialComparison p T.opens) (he : IsDifferentialComparison p T.opens e)
    (h : Represents p T c) :
    PairRepresents p T.opens (fun a b ↦ dlog p _ (T.transition a b)) c := by
  let K := differentialCech p T.opens
  let a := pairCochain p T.opens (relativeDifferentials p)
    (fun i j ↦ dlog p _ (T.transition i j))
  obtain ⟨(z : K.cycles 1), hz, hc⟩ := h
  have ha : K.d 1 2 a = 0 := dlog_cech_cocycle p M T
  let n := (ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2)
  let z' : K.cycles 1 := K.cyclesMk a 2 n ha
  have hz' : K.iCycles 1 z' = a := K.i_cyclesMk a 2 n ha
  have heq : z = z' := by
    apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
    rw [hz']
    funext t
    exact (hz t).trans (dlog_pairCochain p T t).symm
  exact ⟨ha, e, he, (hc e he).trans (congrArg (K.homologyπ 1) heq)⟩

end Choice

end SchemeFoundations.DifferentialChernClassConstruction
namespace SchemeFoundations.DifferentialChernClassConstruction

open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open HomologicalComplex

open private cochainFamily cochainFamily_diff singletonTuple tupleOpen_singleton
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

section PrimitiveComparison

variable {k : Type u} [Field k] {X : Scheme.{u}} {J : Type u} [LinearOrder J]
  (p : X ⟶ base k) (U : J → X.Opens)

local notation "P" => Over.mk p

private def zeroCochain (F : X.Modules) (s : ∀ a, Γ(F, U a)) :
    (SheafCech (X := P) U F).X 0 :=
  fun e ↦ res F (iInf_le _ 0) (s (e 0))

private lemma zeroCochain_family (F : X.Modules) (s : ∀ a, Γ(F, U a)) (a : J) :
    cochainFamily P U F (zeroCochain p U F s) a = s a := by
  change res F (tupleOpen_singleton P U a).ge (res F (iInf_le _ 0) (s a)) = s a
  erw [res_comp, res_refl]

set_option backward.isDefEq.respectTransparency false in
private lemma differential_zeroCochain (F E : X.Modules) (η : F ⟶ E)
    (z : ∀ a b, Γ(F, U a ⊓ U b)) (s : ∀ a, Γ(E, U a))
    (hs : ∀ a b, res E inf_le_left (s a) - res E inf_le_right (s b) =
      η.app (U a ⊓ U b) (z a b)) :
    (SheafCech (X := P) U E).d 0 1 (zeroCochain p U E s) =
      -((sheafCechFunctor (X := P) U).map η).f 1 (pairCochain p U F z) := by
  funext e
  rw [cochainFamily_diff, zeroCochain_family, zeroCochain_family]
  let h : tupleOpen U e ≤ U (e 0) ⊓ U (e 1) := le_inf (iInf_le _ 0) (iInf_le _ 1)
  have he := congrArg (res E h) (hs (e 0) (e 1))
  rw [map_sub, res_comp, res_comp, res_app] at he
  change res E (h.trans inf_le_right) (s (e 1)) - res E (h.trans inf_le_left) (s (e 0)) =
    -(η.app _ (res F h (z (e 0) (e 1))))
  rw [← he, neg_sub]

set_option backward.isDefEq.respectTransparency false in
private lemma map_zeroCochain (F E : X.Modules) (δ : F ⟶ E)
    (s : ∀ a, Γ(F, U a)) (x : Γ(E, ⊤))
    (hx : ∀ a, res E le_top x = δ.app (U a) (s a)) :
    ((sheafCechFunctor (X := P) U).map δ).f 0 (zeroCochain p U F s) =
      sectionAugmentation (X := P) U E x := by
  funext e
  let h : tupleOpen U e ≤ U (e 0) := iInf_le _ 0
  change δ.app _ (res F h (s (e 0))) = res E le_top x
  rw [← res_app, ← hx, res_comp]

end PrimitiveComparison

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction
open CategoryTheory Limits AlgebraicGeometry
open HomologicalComplex HomologicalComplex₂
open LinearAlgebraicGroups.Specs.OrderedCechComparison
noncomputable section
variable {A : Type u} [CommRing A]

private theorem intEmbedding_at (p : ℕ) : intEmbedding.f p = (p : ℤ) := by
  simp [intEmbedding]

set_option backward.isDefEq.respectTransparency false in
private theorem doubleComponent_dHorizontal
    (K : HomologicalComplex₂ (ModuleCat.{u} A) (.up ℕ) (.up ℕ)) (p p' q : ℕ) :
    ((extendDouble K).d (p : ℤ) (p' : ℤ)).f (q : ℤ) ≫ (doubleComponentIso K p' q).hom =
      (doubleComponentIso K p q).hom ≫ (K.d p p').f q := by
  let E := intEmbedding.extendFunctor (ModuleCat.{u} A)
  let L := (E.mapHomologicalComplex (.up ℕ)).obj K
  change ((L.extend intEmbedding).d (p : ℤ) (p' : ℤ)).f (q : ℤ) ≫ _ = _
  rw [L.extend_d_eq intEmbedding (intEmbedding_at p) (intEmbedding_at p')]
  simp only [HomologicalComplex.comp_f, doubleComponentIso, Iso.trans_hom,
    Functor.mapIso_hom, HomologicalComplex.eval_map, Category.assoc]
  have hL : (L.d p p').f (q : ℤ) =
      ((K.X p).extendXIso intEmbedding (intEmbedding_at q)).hom ≫ (K.d p p').f q ≫
        ((K.X p').extendXIso intEmbedding (intEmbedding_at q)).inv :=
    extendMap_f _ _ (intEmbedding_at q)
  let e := L.extendXIso intEmbedding (intEmbedding_at p)
  let e' := L.extendXIso intEmbedding (intEmbedding_at p')
  let d := (K.X p).extendXIso intEmbedding (intEmbedding_at q)
  let d' := (K.X p').extendXIso intEmbedding (intEmbedding_at q)
  change e.hom.f _ ≫ (L.d p p').f _ ≫ e'.inv.f _ ≫ e'.hom.f _ ≫ d'.hom =
    e.hom.f _ ≫ d.hom ≫ (K.d p p').f _
  have he : e'.inv.f (q : ℤ) ≫ e'.hom.f (q : ℤ) = 𝟙 _ := congr($(e'.inv_hom_id).f (q : ℤ))
  rw [← Category.assoc (e'.inv.f _) (e'.hom.f _) d'.hom, he, Category.id_comp, hL]
  change e.hom.f (q : ℤ) ≫ ((d.hom ≫ (K.d p p').f q ≫ d'.inv) ≫ d'.hom) =
    e.hom.f (q : ℤ) ≫ d.hom ≫ (K.d p p').f q
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem doubleComponent_dVertical
    (K : HomologicalComplex₂ (ModuleCat.{u} A) (.up ℕ) (.up ℕ)) (p q q' : ℕ) :
    ((extendDouble K).X (p : ℤ)).d (q : ℤ) (q' : ℤ) ≫ (doubleComponentIso K p q').hom =
      (doubleComponentIso K p q).hom ≫ (K.X p).d q q' := by
  let E := intEmbedding.extendFunctor (ModuleCat.{u} A)
  let L := (E.mapHomologicalComplex (.up ℕ)).obj K
  let e := L.extendXIso intEmbedding (intEmbedding_at p)
  change ((L.extend intEmbedding).X (p : ℤ)).d (q : ℤ) (q' : ℤ) ≫
      e.hom.f (q' : ℤ) ≫ ((K.X p).extendXIso intEmbedding (intEmbedding_at q')).hom =
    (e.hom.f (q : ℤ) ≫ ((K.X p).extendXIso intEmbedding (intEmbedding_at q)).hom) ≫
      (K.X p).d q q'
  rw [← HomologicalComplex.Hom.comm_assoc, Category.assoc]
  change e.hom.f (q : ℤ) ≫ ((K.X p).extend intEmbedding).d (q : ℤ) (q' : ℤ) ≫ _ = _
  rw [(K.X p).extend_d_eq intEmbedding (intEmbedding_at q) (intEmbedding_at q')]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem doubleComponent_totalDifferential
    (K : HomologicalComplex₂ (ModuleCat.{u} A) (.up ℕ) (.up ℕ)) :
    let D := extendDouble K
    (doubleComponentIso K 0 0).inv ≫ D.ιTotal (.up ℤ) 0 0 0 rfl ≫ (D.total (.up ℤ)).d 0 1 =
      (K.d 0 1).f 0 ≫ (doubleComponentIso K 1 0).inv ≫ D.ιTotal (.up ℤ) 1 0 1 rfl
      + (K.X 0).d 0 1 ≫ (doubleComponentIso K 0 1).inv ≫ D.ιTotal (.up ℤ) 0 1 1 rfl := by
  dsimp only
  let D := extendDouble K
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, D.ι_D₁, D.ι_D₂,
    D.d₁_eq (.up ℤ) (show (ComplexShape.up ℤ).Rel 0 1 by decide) 0 1 rfl,
    D.d₂_eq (.up ℤ) 0 (show (ComplexShape.up ℤ).Rel 0 1 by decide) 1 rfl]
  change (doubleComponentIso K 0 0).inv ≫ ((1 : ℤˣ) • _ + (1 : ℤˣ) • _) = _
  simp only [one_smul, Preadditive.comp_add, ← Category.assoc]
  congr 1
  · congr 1
    apply (cancel_mono (doubleComponentIso K 1 0).hom).mp
    change (doubleComponentIso K 0 0).inv ≫
      ((extendDouble K).d (0 : ℤ) 1).f 0 ≫ (doubleComponentIso K 1 0).hom = _
    erw [doubleComponent_dHorizontal K 0 1 0]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  · congr 1
    apply (cancel_mono (doubleComponentIso K 0 1).hom).mp
    change (doubleComponentIso K 0 0).inv ≫
      ((extendDouble K).X (0 : ℤ)).d 0 1 ≫ (doubleComponentIso K 0 1).hom = _
    erw [doubleComponent_dVertical K 0 0 1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]


def cycleClass {ι : Type*} {shape : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} A) shape) {i j : ι} (h : shape.next i = j)
    (x : K.X i) (hx : K.d i j x = 0) : K.homology i :=
  K.homologyπ i (K.cyclesMk x j h hx)

private lemma cycleClass_opcycles {ι : Type*} {shape : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} A) shape) {i j : ι} (h : shape.next i = j)
    (x : K.X i) (hx : K.d i j x = 0) :
    K.homologyι i (cycleClass K h x hx) = K.pOpcycles i x := by
  unfold cycleClass
  rw [← ConcreteCategory.comp_apply, homology_π_ι, ConcreteCategory.comp_apply]
  congr 1
  exact K.i_cyclesMk x j h hx

lemma cycleClass_map {ι : Type*} {shape : ComplexShape ι}
    {K L : HomologicalComplex (ModuleCat.{u} A) shape} (g : K ⟶ L)
    {i j : ι} (h : shape.next i = j) (x : K.X i) (hx : K.d i j x = 0)
    (hg : L.d i j (g.f i x) = 0) :
    homologyMap g i (cycleClass K h x hx) = cycleClass L h (g.f i x) hg := by
  apply (ModuleCat.mono_iff_injective (L.homologyι i)).mp inferInstance
  rw [← ConcreteCategory.comp_apply, homologyι_naturality, ConcreteCategory.comp_apply,
    cycleClass_opcycles, ← ConcreteCategory.comp_apply, p_opcyclesMap,
    ConcreteCategory.comp_apply, cycleClass_opcycles]

lemma cycleClass_boundary {ι : Type*} {shape : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u} A) shape) {i j l : ι} (h : shape.next i = j)
    (hl : shape.prev i = l) (x y : K.X i)
    (hx : K.d i j x = 0) (hy : K.d i j y = 0)
    (z : K.X l) (hz : K.d l i z = x - y) :
    cycleClass K h x hx = cycleClass K h y hy := by
  subst l
  apply (ModuleCat.mono_iff_injective (K.homologyι i)).mp inferInstance
  rw [cycleClass_opcycles, cycleClass_opcycles]
  exact ((K.sc i).moduleCat_pOpcycles_eq_iff x y).mpr ⟨z, hz⟩

private lemma cycleClass_extend (K : CochainComplex (ModuleCat.{u} A) ℕ)
    {i j : ℕ} (h : (ComplexShape.up ℕ).next i = j)
    {i' j' : ℤ} (hi : intEmbedding.f i = i') (_hj : intEmbedding.f j = j')
    (h' : (ComplexShape.up ℤ).next i' = j') (x : K.X i) (hx : K.d i j x = 0)
    (hx' : (K.extend intEmbedding).d i' j' ((K.extendXIso intEmbedding hi).inv x) = 0) :
    (K.extendHomologyIso intEmbedding hi).inv (cycleClass K h x hx) =
      cycleClass (K.extend intEmbedding) h' ((K.extendXIso intEmbedding hi).inv x) hx' := by
  unfold cycleClass
  rw [← ConcreteCategory.comp_apply, homologyπ_extendHomologyIso_inv,
    ConcreteCategory.comp_apply]
  congr 1
  apply (ModuleCat.mono_iff_injective ((K.extend intEmbedding).iCycles i')).mp inferInstance
  rw [← ConcreteCategory.comp_apply, extendCyclesIso_inv_iCycles, ConcreteCategory.comp_apply]
  have h₁ : K.iCycles i (K.cyclesMk x j h hx) = x := K.i_cyclesMk x j h hx
  have h₂ : (K.extend intEmbedding).iCycles i' _ = _ :=
    (K.extend intEmbedding).i_cyclesMk ((K.extendXIso intEmbedding hi).inv x) j' h' hx'
  rw [h₁, h₂]

end
end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open HomologicalComplex

section RepresentsPrimitive

variable {k : Type u} [Field k] {X : Scheme.{u}} {J : Type u} [LinearOrder J]
  (p : X ⟶ base k) (U : J → X.Opens)

local notation "P" => Over.mk p

private def sectionsFunctorResolutionIso (F : X.Modules) (I : InjectiveResolution F) :
    (cohomology (k := k) P 1).obj F ≅
      (((sectionsFunctor (k := k) P).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology 1 :=
  @InjectiveResolution.isoRightDerivedObj X.Modules inferInstance (ModuleCat.{u} k) inferInstance
    inferInstance inferInstance inferInstance F I (sectionsFunctor (k := k) P)
    (instAdditiveModulesLeftSchemeModuleCatSectionsFunctor P) 1

/-- Compute the specified derived section group using any injective resolution. -/
def sectionResolutionIso (F : X.Modules) (I : InjectiveResolution F) :
    (baseCohomologyValue p ⊤ 1).obj F ≅
      (((sectionsFunctor (k := k) P).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).homology 1 :=
  ((sectionCohomologyIso p 1).app F).symm ≪≫ sectionsFunctorResolutionIso p F I

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- The differential of local primitives represents their pair cochain under
the normalized affine Čech comparison. -/
theorem compares_localPrimitive (F : X.Modules) (I : InjectiveResolution F)
    (z : ∀ a b, Γ(F, U a ⊓ U b))
    (hz : PairCocycle U F z)
    (s : ∀ a, Γ(I.cocomplex.X 0, U a))
    (hs : ∀ a b, res (I.cocomplex.X 0) inf_le_left (s a) -
        res (I.cocomplex.X 0) inf_le_right (s b) =
      (I.ι.f 0).app (U a ⊓ U b) (z a b))
    (x : Γ(I.cocomplex.X 1, ⊤))
    (hx : ∀ a, res (I.cocomplex.X 1) le_top x = (I.cocomplex.d 0 1).app (U a) (s a))
    (hclosed : (I.cocomplex.d 1 2).app ⊤ x = 0)
    (e : ∀ q : ℕ, (baseCohomologyValue p ⊤ q).obj F ≅
      ((orderedCechValue p U).obj F).homology q)
    (he : IsResolutionComparison p U I e) :
    (e 1).hom
      ((sectionResolutionIso p F I).inv
        (cycleClass (((sectionsFunctor (k := k) P).mapHomologicalComplex (.up ℕ)).obj I.cocomplex)
          ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)) x hclosed)) =
    cycleClass ((orderedCechValue p U).obj F)
      ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))
      (pairCochain p U F z) (pairCochain_closed p U F z hz) := by
  let C := (orderedCechValue p U).obj F
  let G := ((sectionsFunctor (k := k) P).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let K := resolutionDouble (X := P) U I.cocomplex
  let D := extendDouble K
  let T := D.total (.up ℤ)
  let η : F ⟶ I.cocomplex.X 0 := I.ι.f 0
  let c : C.X 1 := pairCochain p U F z
  let u : (K.X 0).X 0 := zeroCochain p U (I.cocomplex.X 0) s
  let u₀ : T.X 0 := D.ιTotal (.up ℤ) 0 0 0 rfl ((doubleComponentIso K 0 0).inv u)
  obtain ⟨a, b, _, hb, ha_f, hb_f, hcomp, _⟩ := he
  let x' := (G.extendXIso intEmbedding (intEmbedding_at 1)).inv x
  let c' := (C.extendXIso intEmbedding (intEmbedding_at 1)).inv c
  have hH : (K.d 0 1).f 0 u = -((orderedCechValue p U).map η).f 1 c :=
    differential_zeroCochain p U F _ η z s hs
  have hV : (K.X 0).d 0 1 u = sectionAugmentation (X := P) U (I.cocomplex.X 1) x :=
    map_zeroCochain p U _ _ (I.cocomplex.d 0 1) s x hx
  have hBoundary : T.d 0 1 u₀ = a.f 1 x' - b.f 1 c' := by
    have ht := ConcreteCategory.congr_hom (doubleComponent_totalDifferential K) u
    erw [ha_f 1, hb_f 1]
    simp only [ConcreteCategory.comp_apply, x', c']
    have hxx : (G.extendXIso intEmbedding (intEmbedding_at 1)).hom
        ((G.extendXIso intEmbedding (intEmbedding_at 1)).inv x) = x :=
      (G.extendXIso intEmbedding (intEmbedding_at 1)).inv_hom_id_apply x
    have hcc : (C.extendXIso intEmbedding (intEmbedding_at 1)).hom
        ((C.extendXIso intEmbedding (intEmbedding_at 1)).inv c) = c :=
      (C.extendXIso intEmbedding (intEmbedding_at 1)).inv_hom_id_apply c
    erw [hxx, hcc]
    refine ht.trans ?_
    simp only [ConcreteCategory.comp_apply, ModuleCat.hom_add,
      LinearMap.add_apply, hH, hV, map_neg, sub_eq_add_neg, add_comm]
    rfl
  let hn := (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  let hi := (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel 1 2 by decide)
  let hp := (ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel 0 1 by decide)
  have hx' : (G.extend intEmbedding).d 1 2 x' = 0 := by
    erw [G.extend_d_eq intEmbedding (intEmbedding_at 1) (intEmbedding_at 2)]
    simp only [ConcreteCategory.comp_apply, x']
    erw [(G.extendXIso intEmbedding (intEmbedding_at 1)).inv_hom_id_apply]
    change (G.extendXIso intEmbedding (intEmbedding_at 2)).inv
      ((I.cocomplex.d 1 2).app ⊤ x) = 0
    rw [hclosed, map_zero]
  have hc' : (C.extend intEmbedding).d 1 2 c' = 0 := by
    erw [C.extend_d_eq intEmbedding (intEmbedding_at 1) (intEmbedding_at 2)]
    simp only [ConcreteCategory.comp_apply, c']
    erw [(C.extendXIso intEmbedding (intEmbedding_at 1)).inv_hom_id_apply,
      show C.d 1 2 c = 0 from pairCochain_closed p U F z hz, map_zero]
  have ha' : T.d 1 2 (a.f 1 x') = 0 := by
    rw [← ConcreteCategory.comp_apply]
    erw [a.comm 1 2]
    rw [ConcreteCategory.comp_apply, hx', map_zero]
  have hb' : T.d 1 2 (b.f 1 c') = 0 := by
    rw [← ConcreteCategory.comp_apply]
    erw [b.comm 1 2]
    rw [ConcreteCategory.comp_apply, hc', map_zero]
  have h := cycleClass_boundary T hi hp _ _ ha' hb' u₀ hBoundary
  rw [← cycleClass_map a hi x' hx' ha', ← cycleClass_map b hi c' hc' hb',
    ← cycleClass_extend G hn (intEmbedding_at 1) (intEmbedding_at 2) hi x hclosed hx',
    ← cycleClass_extend C hn (intEmbedding_at 1) (intEmbedding_at 2) hi c
      (pairCochain_closed p U F z hz) hc'] at h
  let f := (sectionCohomologyIso p 1).hom.app F
  let g := (sectionsFunctorResolutionIso p F I)
  have hc := hcomp 1
  have hEq := ConcreteCategory.congr_hom hc (f (g.inv (cycleClass G hn x hclosed)))
  have : QuasiIso b := hb
  apply (ConcreteCategory.bijective_of_isIso ((C.extendHomologyIso intEmbedding
    (intEmbedding_at 1)).inv ≫ homologyMap b (1 : ℤ))).injective
  rw [ConcreteCategory.comp_apply] at hEq
  have hleft : (sectionCohomologyIso p 1).inv.app F (f (g.inv (cycleClass G hn x hclosed))) =
      g.inv (cycleClass G hn x hclosed) := ((sectionCohomologyIso p 1).app F).hom_inv_id_apply _
  simp only [ConcreteCategory.comp_apply, hleft] at hEq
  have hg : g.hom (g.inv (cycleClass G hn x hclosed)) = cycleClass G hn x hclosed :=
    g.inv_hom_id_apply _
  change _ = homologyMap a (1 : ℤ) ((G.extendHomologyIso intEmbedding
    (intEmbedding_at 1)).inv (g.hom (g.inv (cycleClass G hn x hclosed)))) at hEq
  rw [hg] at hEq
  exact hEq.trans h

end RepresentsPrimitive

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

section FrameRefinement

variable {X S : Scheme.{u}} {M : X.Modules} {J K : Type u}
  (T : AffineFrames M J) (T' : AffineFrames M K)

private lemma res_frameEquation {U V W B : X.Opens} {s : Γ(M, U)} {t : Γ(M, V)}
    (hU : W ≤ U) (hV : W ≤ V) (hB : B ≤ W) (g : (Γ(X, W))ˣ)
    (h : res M hV t = (g : Γ(X, W)) • res M hU s) :
    res M (hB.trans hV) t = (restrictUnit hB g : Γ(X, B)) • res M (hB.trans hU) s := by
  have hr := congrArg (res M hB) h
  rw [res_comp, res_smul, res_comp] at hr
  exact hr

private def crossUnit (a : J) (b : K) : (Γ(X, T.opens a ⊓ T'.opens b))ˣ :=
  frameChange (T.isFrame a) (T'.isFrame b) inf_le_left inf_le_right

private lemma crossFrame (a : J) (b : K) {W : X.Opens}
    (ha : W ≤ T.opens a) (hb : W ≤ T'.opens b) :
    res M hb (T'.frame b) =
      (restrictUnit (le_inf ha hb) (crossUnit T T' a b) : Γ(X, W)) • res M ha (T.frame a) :=
  res_frameEquation inf_le_left inf_le_right (le_inf ha hb) (crossUnit T T' a b)
    (frameChange_spec (T.isFrame a) (T'.isFrame b) inf_le_left inf_le_right)

private lemma crossUnits_comm (a a' : J) (b b' : K) {W : X.Opens}
    (ha : W ≤ T.opens a) (ha' : W ≤ T.opens a')
    (hb : W ≤ T'.opens b) (hb' : W ≤ T'.opens b') :
    restrictUnit (le_inf ha ha') (T.transition a a') *
        restrictUnit (le_inf ha' hb') (crossUnit T T' a' b') =
      restrictUnit (le_inf ha hb) (crossUnit T T' a b) *
        restrictUnit (le_inf hb hb') (T'.transition b b') := by
  let g := restrictUnit (le_inf ha ha') (T.transition a a')
  let h := restrictUnit (le_inf ha' hb') (crossUnit T T' a' b')
  let i := restrictUnit (le_inf ha hb) (crossUnit T T' a b)
  let j := restrictUnit (le_inf hb hb') (T'.transition b b')
  have hg : res M ha' (T.frame a') = (g : Γ(X, W)) • res M ha (T.frame a) :=
    res_frameEquation inf_le_left inf_le_right (le_inf ha ha') (T.transition a a')
      (T.transition_eq a a')
  have hh : res M hb' (T'.frame b') = (h : Γ(X, W)) • res M ha' (T.frame a') :=
    crossFrame T T' a' b' ha' hb'
  have hi : res M hb (T'.frame b) = (i : Γ(X, W)) • res M ha (T.frame a) :=
    crossFrame T T' a b ha hb
  have hj : res M hb' (T'.frame b') = (j : Γ(X, W)) • res M hb (T'.frame b) :=
    res_frameEquation inf_le_left inf_le_right (le_inf hb hb') (T'.transition b b')
      (T'.transition_eq b b')
  apply Units.ext
  apply frameScalar_injective (T.isFrame a) ha
  change (↑g * ↑h : Γ(X, W)) • res M ha (T.frame a) =
    (↑i * ↑j : Γ(X, W)) • res M ha (T.frame a)
  rw [mul_comm (↑g : Γ(X, W)), mul_comm (↑i : Γ(X, W)), mul_smul, mul_smul,
    ← hg, ← hh, ← hi, ← hj]

/-- The two transition cocycles differ by the change of local frames on the
refinement whose members are the intersections of the two covers. -/
theorem crossDlog_coboundary (p : X ⟶ S) (a a' : J) (b b' : K) {W : X.Opens}
    (ha : W ≤ T.opens a) (ha' : W ≤ T.opens a')
    (hb : W ≤ T'.opens b) (hb' : W ≤ T'.opens b') :
    res (relativeDifferentials p) (le_inf ha ha') (dlog p _ (T.transition a a')) +
      res (relativeDifferentials p) (le_inf ha' hb') (dlog p _ (crossUnit T T' a' b')) =
    res (relativeDifferentials p) (le_inf ha hb) (dlog p _ (crossUnit T T' a b)) +
      res (relativeDifferentials p) (le_inf hb hb') (dlog p _ (T'.transition b b')) := by
  let D := relativeDifferentials p
  have hr {U : X.Opens} (h : W ≤ U) (g : (Γ(X, U))ˣ) :
      res D h (dlog p U g) = dlog p W (restrictUnit h g) := dlog_restrict p h g
  rw [hr, hr, hr, hr, ← dlog_mul, ← dlog_mul, crossUnits_comm T T' a a' b b' ha ha' hb hb']

end FrameRefinement

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses

section CommonRefinement

variable {X S : Scheme.{u}} {M : X.Modules} {J K : Type u}
  (T : AffineFrames M J) (T' : AffineFrames M K) (p : X ⟶ S)

private def refinementOpens (a : J × K) : X.Opens := T.opens a.1 ⊓ T'.opens a.2

private lemma refinement_covers : (⨆ a, refinementOpens T T' a) = ⊤ := by
  change (⨆ i : J × K, T.opens i.1 ⊓ T'.opens i.2) = ⊤
  rw [← iSup_inf_iSup, T.cover, T'.cover, inf_idem]

set_option backward.isDefEq.respectTransparency false in
/-- The global cycles produced by two trivializations differ by the
differential of a global primitive obtained on their common refinement. -/
theorem glueDifference_on_refinement
    (I : InjectiveResolution (relativeDifferentials p))
    (s : ∀ a, Γ(I.cocomplex.X 0, T.opens a))
    (s' : ∀ b, Γ(I.cocomplex.X 0, T'.opens b))
    (hs : ∀ a b, res (I.cocomplex.X 0) inf_le_left (s a) -
      res (I.cocomplex.X 0) inf_le_right (s b) =
        (I.ι.f 0).app _ (dlog p _ (T.transition a b)))
    (hs' : ∀ a b, res (I.cocomplex.X 0) inf_le_left (s' a) -
      res (I.cocomplex.X 0) inf_le_right (s' b) =
        (I.ι.f 0).app _ (dlog p _ (T'.transition a b)))
    (x x' : Γ(I.cocomplex.X 1, ⊤))
    (hx : ∀ a, res (I.cocomplex.X 1) le_top x = (I.cocomplex.d 0 1).app _ (s a))
    (hx' : ∀ a, res (I.cocomplex.X 1) le_top x' = (I.cocomplex.d 0 1).app _ (s' a)) :
    ∃ y : Γ(I.cocomplex.X 0, ⊤), (I.cocomplex.d 0 1).app ⊤ y = x - x' := by
  let F := relativeDifferentials p
  let E := I.cocomplex.X 0
  let E' := I.cocomplex.X 1
  let η : F ⟶ E := I.ι.f 0
  let δ : E ⟶ E' := I.cocomplex.d 0 1
  let W := refinementOpens T T'
  let w (a : J × K) : Γ(F, W a) := dlog p _ (crossUnit T T' a.1 a.2)
  let t (a : J × K) : Γ(E, W a) :=
    res E (show W a ≤ T.opens a.1 from inf_le_left) (s a.1) -
      res E (show W a ≤ T'.opens a.2 from inf_le_right) (s' a.2) - η.app _ (w a)
  let A : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨E.presheaf, E.isSheaf⟩
  have ht : TopCat.Presheaf.IsCompatible A.obj W t := by
    intro a b
    let B := W a ⊓ W b
    let ha : B ≤ T.opens a.1 := inf_le_left.trans inf_le_left
    let hb : B ≤ T.opens b.1 := inf_le_right.trans inf_le_left
    let ha' : B ≤ T'.opens a.2 := inf_le_left.trans inf_le_right
    let hb' : B ≤ T'.opens b.2 := inf_le_right.trans inf_le_right
    let c := res F (le_inf ha hb) (dlog p _ (T.transition a.1 b.1))
    let c' := res F (le_inf ha' hb') (dlog p _ (T'.transition a.2 b.2))
    let wa := res F (le_inf ha ha') (w a)
    let wb := res F (le_inf hb hb') (w b)
    let sa := res E ha (s a.1)
    let sb := res E hb (s b.1)
    let sa' := res E ha' (s' a.2)
    let sb' := res E hb' (s' b.2)
    have hsa : sa - sb = η.app B c := by
      have h := congrArg (res E (le_inf ha hb)) (hs a.1 b.1)
      change res E _ (res E inf_le_left _ - res E inf_le_right _) = res E _ (η.app _ _) at h
      rw [map_sub, res_comp, res_comp, res_app] at h
      exact h
    have hsa' : sa' - sb' = η.app B c' := by
      have h := congrArg (res E (le_inf ha' hb')) (hs' a.2 b.2)
      change res E _ (res E inf_le_left _ - res E inf_le_right _) = res E _ (η.app _ _) at h
      rw [map_sub, res_comp, res_comp, res_app] at h
      exact h
    have hw : c + wb = wa + c' := crossDlog_coboundary T T' p a.1 b.1 a.2 b.2 ha hb ha' hb'
    have hη := congrArg (η.app B) hw
    rw [map_add, map_add] at hη
    change res E inf_le_left (t a) = res E inf_le_right (t b)
    dsimp only [t]
    erw [map_sub, map_sub, map_sub, map_sub, res_comp, res_comp, res_comp, res_comp, res_app,
      res_app]
    change sa - sa' - η.app B wa = sb - sb' - η.app B wb
    rw [sub_eq_iff_eq_add.mp hsa, sub_eq_iff_eq_add.mp hsa', eq_sub_of_add_eq hη]
    abel
  have hW := refinement_covers T T'
  obtain ⟨y, hy, _⟩ := A.existsUnique_gluing' W ⊤ (fun a ↦ (W a).leTop) hW.ge t ht
  refine ⟨y, ?_⟩
  let B : TopCat.Sheaf AddCommGrpCat X.carrier := ⟨E'.presheaf, E'.isSheaf⟩
  apply B.eq_of_locally_eq' W ⊤ (fun a ↦ (W a).leTop) hW.ge
  intro a
  have hya : res E le_top y = t a := hy a
  have hh : δ.app (W a) (η.app (W a) (w a)) = 0 := by
    have hz : η ≫ δ = 0 := I.ι_f_zero_comp_complex_d
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hz,
      Scheme.Modules.Hom.zero_app]
    rfl
  change res E' le_top (δ.app ⊤ y) = res E' le_top (x - x')
  rw [res_app, hya]
  rw [(res E' (show W a ≤ ⊤ from le_top)).map_sub x x']
  have hr : res E' le_top x = res E' (inf_le_left : W a ≤ T.opens a.1)
      ((I.cocomplex.d 0 1).app _ (s a.1)) := by
    rw [← hx, res_comp]
  have hr' : res E' le_top x' = res E' (inf_le_right : W a ≤ T'.opens a.2)
      ((I.cocomplex.d 0 1).app _ (s' a.2)) := by
    rw [← hx', res_comp]
  erw [hr, hr', res_app, res_app]
  change δ.app (W a) (res E (show W a ≤ T.opens a.1 from inf_le_left) (s a.1) -
      res E (show W a ≤ T'.opens a.2 from inf_le_right) (s' a.2) -
        η.app (W a) (w a)) = _
  rw [map_sub, map_sub, hh, sub_zero]
  rfl

end CommonRefinement

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.AffineCoverCohomology
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open _root_.SchemeFoundations.LineBundleSpecs (IsLineBundle LineBundle Pic picClass)
open HomologicalComplex

section Independence

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ base k)

private abbrev globalComplexOfResolution {F : X.Modules} (I : InjectiveResolution F) :=
  ((sectionsFunctor (k := k) (Over.mk p)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex

private def globalClassOfCycle (I : InjectiveResolution (relativeDifferentials p))
    (x : Γ(I.cocomplex.X 1, ⊤)) (hx : (I.cocomplex.d 1 2).app ⊤ x = 0) : HOne p :=
  (sectionResolutionIso p (relativeDifferentials p) I).inv
    (cycleClass (globalComplexOfResolution p I)
      ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)) x hx)

set_option backward.isDefEq.respectTransparency false in
private lemma represents_gluedPrimitive [IsSeparated p] {J : Type u} [LinearOrder J] [Fintype J]
    {M : X.Modules} (T : AffineFrames M J) (I : InjectiveResolution (relativeDifferentials p))
    (s : ∀ a, Γ(I.cocomplex.X 0, T.opens a))
    (hs : ∀ a b, res (I.cocomplex.X 0) inf_le_left (s a) -
      res (I.cocomplex.X 0) inf_le_right (s b) =
      (I.ι.f 0).app _ (dlog p _ (T.transition a b)))
    (x : Γ(I.cocomplex.X 1, ⊤))
    (hx : ∀ a, res (I.cocomplex.X 1) le_top x = (I.cocomplex.d 0 1).app _ (s a))
    (hclosed : (I.cocomplex.d 1 2).app ⊤ x = 0) :
    PairRepresents p T.opens (fun a b ↦ dlog p _ (T.transition a b)) (globalClassOfCycle p I x hclosed) := by
  let F := relativeDifferentials p
  let z (a b : J) : Γ(F, T.opens a ⊓ T.opens b) := dlog p _ (T.transition a b)
  have hz : PairCocycle T.opens F z := fun a b c _ ha hb hc ↦
    dlog_transition_cocycle T p a b c ha hb hc
  have hF : F.IsQuasicoherent := SchemeFoundations.QuasiCoherentDifferentials.quasicoherent p
  obtain ⟨e, _, he⟩ :=
    SchemeFoundations.AffineCoverCohomology.separatedCoverComparison p T.opens T.cover T.isAffine
  refine ⟨pairCochain_closed p T.opens F z hz, e F hF, he F hF, ?_⟩
  exact compares_localPrimitive p T.opens F I z hz s hs x hx hclosed (e F hF) (he F hF I)

set_option backward.isDefEq.respectTransparency false in
private theorem pairChernClass_independent [IsSeparated p] {J K : Type u} [LinearOrder J]
    [Fintype J] [LinearOrder K] [Fintype K]
    {M : X.Modules} (T : AffineFrames M J) (T' : AffineFrames M K) {c c' : HOne p}
    (hc : PairRepresents p T.opens (fun a b ↦ dlog p _ (T.transition a b)) c)
    (hc' : PairRepresents p T'.opens (fun a b ↦ dlog p _ (T'.transition a b)) c') :
    c = c' := by
  let F := relativeDifferentials p
  let I := injectiveResolution F
  let z (a b : J) := dlog p _ (T.transition a b)
  let z' (a b : K) := dlog p _ (T'.transition a b)
  have hz : PairCocycle T.opens F z := fun a b c _ ha hb hc ↦
    dlog_transition_cocycle T p a b c ha hb hc
  have hz' : PairCocycle T'.opens F z' := fun a b c _ ha hb hc ↦
    dlog_transition_cocycle T' p a b c ha hb hc
  obtain ⟨s, hs⟩ := exists_localPrimitives p T.opens F T.cover I z hz
  obtain ⟨s', hs'⟩ := exists_localPrimitives p T'.opens F T'.cover I z' hz'
  obtain ⟨x, hx, hclosed⟩ := glueDifferentials T.opens F T.cover I z s hs
  obtain ⟨x', hx', hclosed'⟩ := glueDifferentials T'.opens F T'.cover I z' s' hs'
  have h₁ := represents_gluedPrimitive p T I s hs x hx hclosed
  have h₂ := represents_gluedPrimitive p T' I s' hs' x' hx' hclosed'
  rw [represents_unique p T.opens z hc h₁, represents_unique p T'.opens z' hc' h₂]
  obtain ⟨y, hy⟩ := glueDifference_on_refinement T T' p I s s' hs hs' x x' hx hx'
  unfold globalClassOfCycle
  congr 1
  exact cycleClass_boundary (globalComplexOfResolution p I)
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))
    ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
    x x' hclosed hclosed' y hy

/-- The logarithmic class is independent of the finite affine cover and of
the local frames. -/
theorem coverChernClass_independent [IsSeparated p] {J K : Type u} [LinearOrder J]
    [Fintype J] [LinearOrder K] [Fintype K]
    {M : X.Modules} (T : AffineFrames M J) (T' : AffineFrames M K) {c c' : HOne p}
    (hc : Represents p T c) (hc' : Represents p T' c') : c = c' := by
  let F := relativeDifferentials p
  have hF : F.IsQuasicoherent := SchemeFoundations.QuasiCoherentDifferentials.quasicoherent p
  obtain ⟨e, _, he⟩ := SchemeFoundations.AffineCoverCohomology.separatedCoverComparison
    p T.opens T.cover T.isAffine
  obtain ⟨e', _, he'⟩ := SchemeFoundations.AffineCoverCohomology.separatedCoverComparison
    p T'.opens T'.cover T'.isAffine
  exact pairChernClass_independent p T T'
    (pairRepresents_of_frameRepresents p T (e F hF) (he F hF) hc)
    (pairRepresents_of_frameRepresents p T' (e' F hF) (he' F hF) hc')

end Independence

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open _root_.SchemeFoundations.LineBundleSpecs (unit tensor tensorSection sectionMap)
open private isIso_sectionMap_iff tensor_frame tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

section FrameOperations

variable {X : Scheme.{u}} {M N : X.Modules} {J K : Type u}

set_option backward.isDefEq.respectTransparency false in
private def mapAffineFrames (e : M ≅ N) (T : AffineFrames M J) : AffineFrames N J where
  opens := T.opens
  cover := T.cover
  isAffine := T.isAffine
  frame a := e.hom.app _ (T.frame a)
  isFrame a := (isIso_sectionMap_iff _).mpr fun W h ↦ by
    have hb : Function.Bijective (fun b : Γ(X, W) ↦ b • res M h (T.frame a)) :=
      (isIso_sectionMap_iff _).mp (T.isFrame a) W h
    have he := (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp hb
    convert he using 1
    funext r
    change r • res N h (e.hom.app _ (T.frame a)) = e.hom.app _ (r • res M h (T.frame a))
    rw [res_app, Scheme.Modules.Hom.app_smul]
  transition := T.transition
  transition_eq a b := by
    change res N inf_le_right (e.hom.app _ (T.frame b)) =
      (T.transition a b : Γ(X, T.opens a ⊓ T.opens b)) •
        res N inf_le_left (e.hom.app _ (T.frame a))
    rw [res_app, res_app]
    have h := T.transition_eq a b
    change res M inf_le_right (T.frame b) = _ at h
    rw [h, Scheme.Modules.Hom.app_smul]
    rfl

set_option backward.isDefEq.respectTransparency false in
private def refineAffineFrames (T : AffineFrames M J) (V : K → X.Opens)
    (hV : (⨆ a, V a) = ⊤) (haff : ∀ a, IsAffineOpen (V a))
    (f : K → J) (h : ∀ a, V a ≤ T.opens (f a)) : AffineFrames M K where
  opens := V
  cover := hV
  isAffine := haff
  frame a := res M (h a) (T.frame (f a))
  isFrame a := (isIso_sectionMap_iff _).mpr fun W hi ↦ by
    have hb := (isIso_sectionMap_iff _).mp (T.isFrame (f a)) W (hi.trans (h a))
    convert hb using 1
    funext x
    change x • res M hi (res M (h a) (T.frame (f a))) = _
    rw [res_comp]
    rfl
  transition a b := restrictUnit (inf_le_inf (h a) (h b)) (T.transition (f a) (f b))
  transition_eq a b := by
    change res M inf_le_right (res M (h b) (T.frame (f b))) =
      (restrictUnit (inf_le_inf (h a) (h b)) (T.transition (f a) (f b)) :
        Γ(X, V a ⊓ V b)) • res M inf_le_left (res M (h a) (T.frame (f a)))
    rw [res_comp, res_comp]
    exact res_frameEquation inf_le_left inf_le_right (inf_le_inf (h a) (h b))
      (T.transition (f a) (f b)) (T.transition_eq (f a) (f b))

set_option backward.isDefEq.respectTransparency false in
private def tensorAffineFrames (T : AffineFrames M J) (T' : AffineFrames N J)
    (h : T.opens = T'.opens) : AffineFrames (tensor M N) J := by
  rcases T with ⟨U, hAff, hU, s, hs, g, hg⟩
  rcases T' with ⟨V, _, _, t, ht, q, hq⟩
  change U = V at h
  subst V
  refine {
    opens := U
    cover := hU
    isAffine := hAff
    frame := fun i ↦ tensorSection M N _ (s i) (t i)
    isFrame := fun i ↦ tensor_frame (hs i) (ht i)
    transition := fun i j ↦ g i j * q i j
    transition_eq := ?_ }
  intro a b
  let W := U a ⊓ U b
  let ιa : W ⟶ U a := homOfLE inf_le_left
  let ιb : W ⟶ U b := homOfLE inf_le_right
  have hleft : restrictSection ιb (tensorSection M N (U b) (s b) (t b)) =
      tensorSection M N W (restrictSection ιb (s b)) (restrictSection ιb (t b)) :=
    SchemeFoundations.LineBundles.restrictSection_tensorSection ιb (s b) (t b)
  have hright : restrictSection ιa (tensorSection M N (U a) (s a) (t a)) =
      tensorSection M N W (restrictSection ιa (s a)) (restrictSection ιa (t a)) :=
    SchemeFoundations.LineBundles.restrictSection_tensorSection ιa (s a) (t a)
  change restrictSection ιb (tensorSection M N (U b) (s b) (t b)) =
    (↑(g a b * q a b) : Γ(X, W)) • restrictSection ιa (tensorSection M N (U a) (s a) (t a))
  rw [hleft, hright]
  have hs := hg a b
  have ht := hq a b
  change restrictSection ιb (s b) = (↑(g a b) : Γ(X, W)) • restrictSection ιa (s a) at hs
  change restrictSection ιb (t b) = (↑(q a b) : Γ(X, W)) • restrictSection ιa (t a) at ht
  rw [hs, ht]
  exact tensorSection_smul W _ _ _ _

set_option backward.isDefEq.respectTransparency false in
private def unitAffineFrames (U : J → X.Opens) (hU : (⨆ a, U a) = ⊤)
    (hAff : ∀ a, IsAffineOpen (U a)) : AffineFrames (unit X) J where
  opens := U
  cover := hU
  isAffine := hAff
  frame a := (1 : Γ(X, U a))
  isFrame a := (isIso_sectionMap_iff _).mpr fun W h ↦ by
    change Function.Bijective (fun r : Γ(X, W) ↦ r * resRing h (1 : Γ(X, U a)))
    simp only [map_one, mul_one]
    exact Function.bijective_id
  transition _ _ := 1
  transition_eq a b := by
    change resRing (inf_le_right : U a ⊓ U b ≤ U b) 1 =
      1 * resRing (inf_le_left : U a ⊓ U b ≤ U a) 1
    simp only [map_one, mul_one]

end FrameOperations

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.AffineCoverCohomology
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open _root_.SchemeFoundations.LineBundleSpecs (IsLineBundle LineBundle Pic picClass lineBundleIso
  unit tensor)
open HomologicalComplex

section PicardClass

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ base k)

private abbrev finiteOrder (J : Type u) [Fintype J] : LinearOrder J :=
  LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective

private theorem line_hasChern [IsSeparated p] [CompactSpace X] (L : LineBundle X) :
    ∃ x : HOne p, ∀ {J : Type u} [LinearOrder J] [Fintype J] (T : AffineFrames L.val J),
      PairRepresents p T.opens (fun a b ↦ dlog p _ (T.transition a b)) x := by
  obtain ⟨J, inst, ⟨T⟩⟩ := finiteAffineFrames L
  let _ : LinearOrder J := finiteOrder J
  obtain ⟨x, hx⟩ := exists_coverChernClass p L.val T
  refine ⟨x, ?_⟩
  intro K _ _ T'
  obtain ⟨y, hy⟩ := exists_coverChernClass p L.val T'
  exact (pairChernClass_independent p T T' hx hy).symm ▸ hy

private def lineChern [IsSeparated p] [CompactSpace X] (L : LineBundle X) : HOne p :=
  Classical.choose (line_hasChern p L)

private theorem lineChern_represents [IsSeparated p] [CompactSpace X] (L : LineBundle X)
    {J : Type u} [LinearOrder J] [Fintype J] (T : AffineFrames L.val J) :
    PairRepresents p T.opens (fun a b ↦ dlog p _ (T.transition a b)) (lineChern p L) :=
  Classical.choose_spec (line_hasChern p L) T

private theorem lineChern_iso [IsSeparated p] [CompactSpace X]
    {L M : LineBundle X} (h : (lineBundleIso X).r L M) : lineChern p L = lineChern p M := by
  obtain ⟨e⟩ := h
  obtain ⟨J, inst, ⟨T⟩⟩ := finiteAffineFrames L
  let _ : LinearOrder J := finiteOrder J
  exact represents_unique p T.opens _ (lineChern_represents p L T)
    (lineChern_represents p M (mapAffineFrames e T))

/-- The logarithmic differential class on Picard classes over a field. -/
def chernOnPic [IsSeparated p] [CompactSpace X] : Pic X → HOne p :=
  Quotient.lift (lineChern p) (fun _ _ h ↦ lineChern_iso p h)

theorem chernOnPic_represents [IsSeparated p] [CompactSpace X] (L : LineBundle X)
    {J : Type u} [LinearOrder J] [Fintype J] (T : AffineFrames L.val J) :
    PairRepresents p T.opens (fun a b ↦ dlog p _ (T.transition a b)) (chernOnPic p (picClass L)) :=
  lineChern_represents p L T

end PicardClass

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClasses
open Specs.SchemeFoundations.AffineCoverCohomology
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open _root_.SchemeFoundations.LineBundleSpecs (IsLineBundle LineBundle Pic picClass unit tensor)
open HomologicalComplex

open private affineInf from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineCoverCohomology

section Additivity

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ base k)

private lemma cycleClass_add {A : Type u} [CommRing A] (C : CochainComplex (ModuleCat.{u} A) ℕ)
    (a b : C.X 1) (ha : C.d 1 2 a = 0) (hb : C.d 1 2 b = 0)
    (hab : C.d 1 2 (a + b) = 0) :
    let h := (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
    cycleClass C h (a + b) hab = cycleClass C h a ha + cycleClass C h b hb := by
  intro h
  apply (ModuleCat.mono_iff_injective (C.homologyι 1)).mp inferInstance
  rw [map_add, cycleClass_opcycles, cycleClass_opcycles, cycleClass_opcycles, map_add]

private lemma cycleClass_zero {A : Type u} [CommRing A] (C : CochainComplex (ModuleCat.{u} A) ℕ)
    (h₀ : C.d 1 2 0 = 0) :
    cycleClass C ((ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2)) 0 h₀ = 0 := by
  apply (ModuleCat.mono_iff_injective (C.homologyι 1)).mp inferInstance
  rw [cycleClass_opcycles, map_zero, map_zero]

variable {J : Type u} [LinearOrder J] (U : J → X.Opens)

set_option backward.isDefEq.respectTransparency false in
private lemma represents_add (z₁ z₂ : ∀ a b, Γ(relativeDifferentials p, U a ⊓ U b))
    {c₁ c₂ : HOne p} (h₁ : PairRepresents p U z₁ c₁) (h₂ : PairRepresents p U z₂ c₂) :
    PairRepresents p U (fun a b ↦ z₁ a b + z₂ a b) (c₁ + c₂) := by
  let F := relativeDifferentials p
  let C := (orderedCechValue p U).obj F
  let a := pairCochain p U F z₁
  let b := pairCochain p U F z₂
  let z := pairCochain p U F (fun i j ↦ z₁ i j + z₂ i j)
  let n := (ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl)
  obtain ⟨(ha : C.d 1 2 a = 0), e, he, h₁⟩ := h₁
  obtain ⟨(hb : C.d 1 2 b = 0), e', he', h₂⟩ := h₂
  let I := injectiveResolution F
  rw [← comparison_unique p U I (he I) (he' I) 1] at h₂
  have hz : z = a + b := by
    funext t
    exact map_add (res F _) _ _
  have hz₀ : C.d 1 2 z = 0 := by
    rw [hz, map_add, ha, hb, add_zero]
  refine ⟨hz₀, e, he, ?_⟩
  let f := (e 1).hom
  change f c₁ = cycleClass C n a ha at h₁
  change f c₂ = cycleClass C n b hb at h₂
  change f (c₁ + c₂) = cycleClass C n z hz₀
  rw [map_add, h₁, h₂]
  have hz' : C.d 1 2 (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  exact (cycleClass_add C a b ha hb hz').symm.trans (by
    apply (ModuleCat.mono_iff_injective (C.homologyι 1)).mp inferInstance
    rw [cycleClass_opcycles, cycleClass_opcycles, hz])

set_option backward.isDefEq.respectTransparency false in
private lemma represents_zero [Fintype J] [IsSeparated p]
    (hU : (⨆ i, U i) = ⊤) (hAff : ∀ i, IsAffineOpen (U i)) :
    PairRepresents p U (fun _ _ ↦ 0) 0 := by
  let F := relativeDifferentials p
  let C := (orderedCechValue p U).obj F
  let z : C.X 1 := pairCochain p U F (fun _ _ ↦ 0)
  have hz : z = 0 := funext fun _ ↦ map_zero (res F _)
  have hz₀ : C.d 1 2 z = 0 := by rw [hz, map_zero]
  have hF : F.IsQuasicoherent := SchemeFoundations.QuasiCoherentDifferentials.quasicoherent p
  obtain ⟨e, _, he⟩ :=
    SchemeFoundations.AffineCoverCohomology.separatedCoverComparison p U hU hAff
  refine ⟨hz₀, e F hF, he F hF, ?_⟩
  change (_ : HOne p ⟶ C.homology 1) 0 =
    cycleClass C ((ComplexShape.up ℕ).next_eq' (by rfl : (ComplexShape.up ℕ).Rel 1 2)) z hz₀
  rw [map_zero]
  apply (ModuleCat.mono_iff_injective (C.homologyι 1)).mp inferInstance
  rw [cycleClass_opcycles, hz, map_zero, map_zero]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
theorem chernOnPic_tensor [IsSeparated p] [CompactSpace X] (L M : LineBundle X)
    (h : IsLineBundle (tensor L.val M.val)) :
    chernOnPic p (picClass ⟨tensor L.val M.val, h⟩) =
      chernOnPic p (picClass L) + chernOnPic p (picClass M) := by
  classical
  obtain ⟨J, instJ, ⟨T⟩⟩ := finiteAffineFrames L
  obtain ⟨K, instK, ⟨V⟩⟩ := finiteAffineFrames M
  let _ : LinearOrder (J × K) := finiteOrder (J × K)
  let W (a : J × K) := T.opens a.1 ⊓ V.opens a.2
  have hW : (⨆ a, W a) = ⊤ := by
    change (⨆ a : J × K, T.opens a.1 ⊓ V.opens a.2) = ⊤
    rw [← iSup_inf_iSup, T.cover, V.cover, inf_idem]
  have hAff (a : J × K) : IsAffineOpen (W a) := affineInf p (T.isAffine a.1) (V.isAffine a.2)
  let A := refineAffineFrames T W hW hAff Prod.fst (fun _ ↦ inf_le_left)
  let B := refineAffineFrames V W hW hAff Prod.snd (fun _ ↦ inf_le_right)
  let T' := tensorAffineFrames A B rfl
  have hA := chernOnPic_represents p L A
  have hB := chernOnPic_represents p M B
  have hsum := represents_add p W _ _ hA hB
  let z (a b : J × K) : Γ(relativeDifferentials p, W a ⊓ W b) := dlog p _ (T'.transition a b)
  have hT' : PairRepresents p W z (chernOnPic p (picClass ⟨tensor L.val M.val, h⟩)) :=
    chernOnPic_represents p ⟨tensor L.val M.val, h⟩ T'
  refine represents_unique p W z hT' ?_
  let gA (a b : J × K) : (Γ(X, W a ⊓ W b))ˣ := A.transition a b
  let gB (a b : J × K) : (Γ(X, W a ⊓ W b))ˣ := B.transition a b
  have hh (a b : J × K) :
      z a b = dlog p (W a ⊓ W b) (gA a b) + dlog p (W a ⊓ W b) (gB a b) := by
    change dlog p (W a ⊓ W b) (gA a b * gB a b) = _
    exact dlog_mul p _ _ _
  have hz : z = fun a b ↦ dlog p (W a ⊓ W b) (gA a b) + dlog p (W a ⊓ W b) (gB a b) :=
    funext fun a ↦ funext fun b ↦ hh a b
  rw [hz]
  exact hsum

set_option backward.isDefEq.respectTransparency false in
theorem chernOnPic_unit [IsSeparated p] [CompactSpace X] (h : IsLineBundle (unit X)) :
    chernOnPic p (picClass ⟨unit X, h⟩) = 0 := by
  obtain ⟨J, inst, ⟨T⟩⟩ := finiteAffineFrames (⟨unit X, h⟩ : LineBundle X)
  let _ : LinearOrder J := finiteOrder J
  have hT := chernOnPic_represents p ⟨unit X, h⟩ (unitAffineFrames T.opens T.cover T.isAffine)
  have hzero := represents_zero p T.opens T.cover T.isAffine
  apply represents_unique p T.opens _ hT
  change PairRepresents p T.opens (fun _ _ ↦ dlog p _ 1) 0
  simpa only [dlog_one] using hzero

/-- The differential Chern class for separated finite-type schemes over fields. -/
def chernFamily : ChernFamily.{u} := by
  intro k _ X p _ _ _
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  exact chernOnPic p

theorem chernFamily_isChern : IsChernFamily chernFamily.{u} := by
  intro k _ X p _ _ _
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  exact ⟨fun L J _ _ T ↦ frameRepresents_of_pairRepresents p T (chernOnPic_represents p L T),
    chernOnPic_tensor p, chernOnPic_unit p⟩

end Additivity

end SchemeFoundations.DifferentialChernClassConstruction

namespace SchemeFoundations.DifferentialChernClassConstruction

open Specs.SchemeFoundations.DifferentialChernClassConstruction

theorem exists_chernFamily : Construction.{u} :=
  ⟨chernFamily, chernFamily_isChern⟩

end SchemeFoundations.DifferentialChernClassConstruction
