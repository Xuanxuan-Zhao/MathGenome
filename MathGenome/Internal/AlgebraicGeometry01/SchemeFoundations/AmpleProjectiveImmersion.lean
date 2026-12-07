import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmpleProjectiveImmersion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmplePowerGlobalGeneration
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry BigOperators

universe u

namespace SchemeFoundations.AmpleProjectiveImmersion

open LineBundleSpecs
open Specs.SchemeFoundations.AmpleProjectiveImmersion
open Specs.SchemeFoundations.AmplePowerGlobalGeneration
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.SegreClosedImmersion (dimension index product pr₁ pr₂
  productOpen HasSegreCharts)
open Specs.SchemeFoundations.SectionDenominators
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)

open private chartCoordinates_pullback tuple_iso_of_chartCoordinates
  generates_of_cover cover_of_generates chartIso coefficient_injective
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private appLE_comp_apply coordinate_on_smaller from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SegreClosedImmersion
open private appLE_of_hom_eq from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private positiveSectionPower positiveSectionPower_nonvanishing
  tensorSection_smul nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private restrict_advance advance_trans unit_isQuasicoherent
  unit_twist_line unit_section_frame twistPowerIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private moduleHom_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

variable {X S : Scheme.{u}} {a b n : ℕ}

/-- A map defined by a generating family pulls back the universal sections
to that family. -/
private theorem pullback_of_chartCoordinates {T : Over S}
    {C : StandardCharts S n} {q : Tuple (projectiveSpace S n).left n} {p : Tuple T.left n}
    {j : T ⟶ projectiveSpace S n}
    (hq : HasChartCoordinates C q (𝟙 (projectiveSpace S n)))
    (hp : HasChartCoordinates C p j) : IsPulledBack j.left q p := by
  have h := chartCoordinates_pullback q (𝟙 _) hq j
  rw [Category.comp_id] at h
  exact tuple_iso_of_chartCoordinates h hp

private theorem proper_immersion_isClosed {T : Over S}
    (j : T ⟶ projectiveSpace S n) [IsImmersion j.left] [IsProper T.hom] :
    IsClosedImmersion j.left := by
  letI : IsProper (projectiveSpace S n).hom := ProperProjectiveSpace.isProper S n
  have h : IsProper (j.left ≫ (projectiveSpace S n).hom) :=
    (Over.w j).symm ▸ inferInstanceAs (IsProper T.hom)
  letI : IsProper j.left := IsProper.of_comp j.left (projectiveSpace S n).hom
  apply IsClosedImmersion.of_isPreimmersion
  simpa only [Set.image_univ] using j.left.isClosedMap (Set.univ : Set T.left) isClosed_univ

private def pairMap {T : Over S} (j : T ⟶ projectiveSpace S a) (k : T ⟶ projectiveSpace S b) :
    T ⟶ product S a b :=
  Over.homMk (pullback.lift j.left k.left ((Over.w j).trans (Over.w k).symm))
    (by simp [Over.w j])

private theorem pairMap_fst {T : Over S}
    (j : T ⟶ projectiveSpace S a) (k : T ⟶ projectiveSpace S b) :
    (pairMap j k).left ≫ pr₁ S a b = j.left := pullback.lift_fst _ _ _

private theorem pairMap_snd {T : Over S}
    (j : T ⟶ projectiveSpace S a) (k : T ⟶ projectiveSpace S b) :
    (pairMap j k).left ≫ pr₂ S a b = k.left := pullback.lift_snd _ _ _

private theorem nonvanishing_product {T : Over S} (p : Tuple T.left a) (q : Tuple T.left b)
    {L : LineBundle T.left} (e : tensor p.line.val q.line.val ≅ L.val)
    (i : Fin (a + 1)) (k : Fin (b + 1)) :
    nonvanishing (e.hom.app ⊤
      (tensorSection p.line.val q.line.val ⊤ (p.sectionAt i) (q.sectionAt k))) =
      nonvanishing (p.sectionAt i) ⊓ nonvanishing (q.sectionAt k) :=
  (nonvanishing_iso (LineBundles.tensorIsLineBundle _ _ _ p.line.property q.line.property)
    L.property e _).trans
    (LineBundles.nonvanishing_tensor p.line.property q.line.property (p.sectionAt i) (q.sectionAt k))

private theorem product_sections_cover {T : Over S} (p : Tuple T.left a) (q : Tuple T.left b)
    {L : LineBundle T.left} (e : tensor p.line.val q.line.val ≅ L.val) :
    (⨆ i : Fin (dimension a b + 1), nonvanishing (e.hom.app ⊤
      (tensorSection p.line.val q.line.val ⊤ (p.sectionAt ((index a b).symm i).1)
        (q.sectionAt ((index a b).symm i).2)))) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i, hi⟩ := (IsOpenCover.mk (cover_of_generates p)).exists_mem x
  obtain ⟨k, hk⟩ := (IsOpenCover.mk (cover_of_generates q)).exists_mem x
  refine Opens.mem_iSup.mpr ⟨index a b (i, k), ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact (nonvanishing_product p q e i k).symm ▸ ⟨hi, hk⟩

private theorem chartCoordinates_product {T : Over S}
    {C : StandardCharts S a} {D : StandardCharts S b} {E : StandardCharts S (dimension a b)}
    {j : T ⟶ projectiveSpace S a} {k : T ⟶ projectiveSpace S b}
    {p : Tuple T.left a} {q : Tuple T.left b}
    (hj : HasChartCoordinates C p j) (hk : HasChartCoordinates D q k)
    {g : product S a b ⟶ projectiveSpace S (dimension a b)} (hg : HasSegreCharts C D E g)
    {r : Tuple T.left (dimension a b)}
    (e : tensor p.line.val q.line.val ≅ r.line.val)
    (hr : ∀ w, r.sectionAt (index a b w) = e.hom.app ⊤
      (tensorSection p.line.val q.line.val ⊤ (p.sectionAt w.1) (q.sectionAt w.2))) :
    HasChartCoordinates E r (pairMap j k ≫ g) := by
  let h := (pairMap j k).left
  intro i
  obtain ⟨v, rfl⟩ := (index a b).surjective i
  let U := nonvanishing (r.sectionAt (index a b v))
  let W := productOpen v C D
  obtain ⟨hW, hcoeff⟩ := hg v
  have hU : U = h ⁻¹ᵁ W := by
    calc
      U = nonvanishing (p.sectionAt v.1) ⊓ nonvanishing (q.sectionAt v.2) :=
        (congrArg nonvanishing (hr v)).trans (nonvanishing_product p q e _ _)
      _ = (j.left ⁻¹ᵁ C.opens v.1) ⊓ (k.left ⁻¹ᵁ D.opens v.2) :=
        congrArg₂ (· ⊓ ·) (hj v.1).choose (hk v.2).choose
      _ = h ⁻¹ᵁ W := by
        change _ = (h ⁻¹ᵁ pr₁ S a b ⁻¹ᵁ C.opens v.1) ⊓ (h ⁻¹ᵁ pr₂ S a b ⁻¹ᵁ D.opens v.2)
        rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
          pairMap_fst j k, pairMap_snd j k]
  refine ⟨hU.trans (congrArg (fun V => h ⁻¹ᵁ V) hW), ?_⟩
  intro l
  obtain ⟨w, rfl⟩ := (index a b).surjective l
  have hleft : U ≤ j.left ⁻¹ᵁ C.opens v.1 := by
    rw [hU, ← pairMap_fst j k, Scheme.Hom.comp_preimage]
    exact h.preimage_mono inf_le_left
  have hright : U ≤ k.left ⁻¹ᵁ D.opens v.2 := by
    rw [hU, ← pairMap_snd j k, Scheme.Hom.comp_preimage]
    exact h.preimage_mono inf_le_right
  have hratio :
      (h ≫ g.left).appLE _ U (hU.trans (congrArg (fun V => h ⁻¹ᵁ V) hW)).le
          (E.coord (index a b v) (index a b w)) =
        j.left.appLE _ U hleft (C.coord v.1 w.1) *
        k.left.appLE _ U hright (D.coord v.2 w.2) := by
    rw [appLE_comp_apply h g.left hW.le hU.le, hcoeff, map_mul,
      ← appLE_comp_apply h (pr₁ S a b) (V := W) inf_le_left hU.le,
      ← appLE_comp_apply h (pr₂ S a b) (V := W) inf_le_right hU.le]
    exact congrArg₂ (· * ·)
      (congrArg (fun c : Γ((projectiveSpace S a).left, C.opens v.1) ⟶ Γ(T.left, U) => c (C.coord v.1 w.1))
        (appLE_of_hom_eq (pairMap_fst j k) _ hleft))
      (congrArg (fun c : Γ((projectiveSpace S b).left, D.opens v.2) ⟶ Γ(T.left, U) => c (D.coord v.2 w.2))
        (appLE_of_hom_eq (pairMap_snd j k) _ hright))
  change restrictModule (V := U) le_top (r.sectionAt (index a b w)) =
    (h ≫ g.left).appLE _ U _ _ • restrictModule (V := U) le_top (r.sectionAt (index a b v))
  rw [hratio]
  -- Compute on the fixed open U before replacing the global sections.
  have local_eq (i : Fin (a + 1) × Fin (b + 1)) :
      restrictModule (V := U) le_top (r.sectionAt (index a b i)) =
        e.hom.app U (tensorSection p.line.val q.line.val U
          (restrictModule le_top (p.sectionAt i.1)) (restrictModule le_top (q.sectionAt i.2))) := by
    rw [hr, moduleHom_naturality]
    exact congrArg (e.hom.app U) (LineBundles.restrictSection_tensorSection (homOfLE le_top) _ _)
  rw [local_eq w, local_eq v, coordinate_on_smaller hj v.1 w.1 hleft,
    coordinate_on_smaller hk v.2 w.2 hright]
  exact (congrArg (e.hom.app U) (tensorSection_smul U _ _ _ _)).trans
    (Scheme.Modules.Hom.app_smul e.hom (U := U) _ _)

private theorem padSections (L : LineBundle X) (k : ℕ)
    (s : ULift.{u} (Fin k) → Section L.val ⊤) (hs : Generates L.val s) :
    ∃ q : Tuple X k, q.line = L := by
  let e := Fintype.equivFinOfCardEq (α := Option (Fin k)) (by simp : Fintype.card (Option (Fin k)) = k + 1)
  let t (j : Fin (k + 1)) : Section L.val ⊤ := ((e.symm j).map fun i => s (ULift.up i)).getD 0
  have h : (⨆ j, nonvanishing (t j)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := (IsOpenCover.mk ((LineBundles.generationCover X L _ s).mp hs)).exists_mem x
    exact Opens.mem_iSup.mpr ⟨e (some i.down), by simpa [t] using hi⟩
  exact ⟨⟨L, t, generates_of_cover L t h⟩, rfl⟩

private theorem tensorPower_isLineBundle (L : LineBundle X) (m : ℕ) :
    IsLineBundle (tensorPower L.val m) :=
  LineBundles.powerIsLineBundle X L.val L.property (Int.ofNat m)

private theorem sameDegreeCover [CompactSpace X] (L : LineBundle X) (hL : IsAmple L) :
    ∃ (ι : Type u) (_ : Fintype ι) (r : ℕ) (_ : 0 < r)
      (s : ι → Section (tensorPower L.val r) ⊤),
      (∀ i, IsAffineOpen (nonvanishing (s i))) ∧ (⨆ i, nonvanishing (s i)) = ⊤ := by
  classical
  let B := {U : X.Opens // U ∈ ampleOpens L.val}
  obtain ⟨I, hI⟩ := hL.isOpenCover.exists_finite_of_compactSpace
  change IsOpenCover (fun i : I => (i.val : B).val) at hI
  have hd (i : I) :
      ∃ (d : ℕ) (_ : 0 < d) (s : Section (tensorPower L.val d) ⊤),
        nonvanishing s = (i.val : B).val := i.val.property.2
  choose d hd t ht using hd
  let r := ∏ i : I, d i
  have hr : 0 < r := Finset.prod_pos (fun i _ => hd i)
  have hm (i : I) : ∃ k : ℕ, r = (k + 1) * d i := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    cases k with
    | zero =>
      exact (Nat.ne_of_gt hr (hk.trans (Nat.mul_zero _))).elim
    | succ k => exact ⟨k, hk.trans (Nat.mul_comm _ _)⟩
  choose k hk using hm
  let e (i : I) : tensorPower L.val ((k i + 1) * d i) ≅ tensorPower L.val r :=
    eqToIso (congrArg (tensorPower L.val) (hk i).symm)
  let s (i : I) : Section (tensorPower L.val r) ⊤ :=
    (e i).hom.app ⊤ (positiveSectionPower (d i) (t i) (k i))
  have he (i : I) : nonvanishing (s i) = (i.val : B).val :=
    (nonvanishing_iso (tensorPower_isLineBundle L _) (tensorPower_isLineBundle L _) (e i) _).trans
      ((positiveSectionPower_nonvanishing L.property _ _ _).trans (ht i))
  refine ⟨I, inferInstance, r, hr, s, fun i => ?_, ?_⟩
  · rw [he]
    exact i.val.property.1
  · simpa only [he] using hI.iSup_eq_top

private theorem advanceUnit_nonvanishing {M : X.Modules} (hM : IsLineBundle M)
    (s : Section M ⊤) (n : ℕ) :
    nonvanishing (advance (F := unit X) s 0 (n + 1) (Nat.zero_le _)
      (show Section (unit X) ⊤ from (1 : Γ(X, ⊤)))) = nonvanishing s := by
  let one : Section (unit X) ⊤ := (1 : Γ(X, ⊤))
  change nonvanishing (advance (F := unit X) s 0 (n + 1) (Nat.zero_le _) one) = _
  induction n with
  | zero =>
    rw [advance_succ s (Nat.zero_le 0), advance_self, multiply_apply]
    have h : nonvanishing one = ⊤ := by
      apply top_unique
      apply le_sSup
      refine ⟨le_rfl, ?_⟩
      exact (congrArg (fun z : Section (unit X) ⊤ => IsIso (sectionMap z))
        (LineBundles.restrictSection_self one)).mpr (unit_section_frame (X := X) ⊤)
    change nonvanishing (tensorSection (unit X) M ⊤ one s) = _
    exact (LineBundles.nonvanishing_tensor (LineBundles.unitIsLineBundle X) hM one s).trans
      ((congrArg (fun W => W ⊓ nonvanishing s) h).trans (top_inf_eq _))
  | succ n ih =>
    rw [advance_succ s (Nat.zero_le (n + 1)), multiply_apply]
    let z : Section (twist (unit X) M (n + 1)) ⊤ := advance (F := unit X) s 0 _ (Nat.zero_le _) one
    exact (LineBundles.nonvanishing_tensor (unit_twist_line hM _) hM z s).trans
      ((congrArg (fun W => W ⊓ nonvanishing s) ih).trans (inf_idem _))

private theorem clearedRatios [CompactSpace X] [QuasiSeparatedSpace X]
    (L : LineBundle X) (r : ℕ)
    {ι : Type u} [Fintype ι] {κ : ι → Type u} [∀ i, Fintype (κ i)]
    (s : ι → Section (tensorPower L.val r) ⊤)
    (g : (i : ι) → κ i → Γ(X, nonvanishing (s i))) :
    ∃ (N : ℕ) (_ : 0 < N) (t : ι → Section (tensorPower L.val (N * r)) ⊤)
      (w : (i : ι) → κ i → Section (tensorPower L.val (N * r)) ⊤),
      (∀ i, nonvanishing (t i) = nonvanishing (s i)) ∧
      (∀ i j, restrictModule (V := nonvanishing (s i)) le_top (w i j) =
        g i j • restrictModule (V := nonvanishing (s i)) le_top (t i)) := by
  classical
  let M : LineBundle X := ⟨tensorPower L.val r, tensorPower_isLineBundle L r⟩
  let U (i : ι) := nonvanishing (s i)
  let s' (i : ι) : Section M.val (U i) := restrictModule le_top (s i)
  have hnum (i : ι) (j : κ i) :
      ∃ (d : ℕ) (w : Section (twist (unit X) M.val d) ⊤),
        restrictModule (V := U i) le_top w =
          advance (F := unit X) (s' i) 0 d (Nat.zero_le d) (g i j) :=
    (SectionDenominators.denominators X M (s i) (unit X) (unit_isQuasicoherent X)).2.1 (g i j)
  choose d v hv using hnum
  let N₀ := Finset.univ.sup (fun ij : Σ i, κ i => d ij.1 ij.2)
  let N := N₀ + 1
  have hd (i : ι) (j : κ i) : d i j ≤ N :=
    (Finset.le_sup (f := fun ij : Σ i, κ i => d ij.1 ij.2) (Finset.mem_univ ⟨i, j⟩)).trans
      (Nat.le_succ N₀)
  let e := twistPowerIso L.val r N
  let t₀ (i : ι) := advance (F := unit X) (s i) 0 N (Nat.zero_le N) (1 : Γ(X, ⊤))
  let w₀ (i : ι) (j : κ i) := advance (F := unit X) (s i) (d i j) N (hd i j) (v i j)
  refine ⟨N, Nat.succ_pos _, fun i => e.hom.app ⊤ (t₀ i),
    fun i j => e.hom.app ⊤ (w₀ i j), ?_, ?_⟩
  · intro i
    exact (nonvanishing_iso (unit_twist_line M.property N) (tensorPower_isLineBundle L _) e
      (t₀ i)).trans (advanceUnit_nonvanishing M.property (s i) N₀)
  · intro i j
    change restrictModule (V := U i) le_top (e.hom.app ⊤ (w₀ i j)) =
      g i j • restrictModule (V := U i) le_top (e.hom.app ⊤ (t₀ i))
    rw [moduleHom_naturality, moduleHom_naturality, ← Scheme.Modules.Hom.app_smul]
    apply congrArg (e.hom.app (U i))
    change restrictSection _ (w₀ i j) = g i j • restrictSection _ (t₀ i)
    dsimp only [w₀, t₀]
    rw [restrict_advance, restrict_advance]
    change advance (F := unit X) (s' i) (d i j) N _ (restrictModule le_top (v i j)) =
      g i j • advance (F := unit X) (s' i) 0 N _ (restrictModule le_top (M := unit X) (1 : Γ(X, ⊤)))
    rw [hv i j, advance_trans]
    have hOne : restrictModule (V := U i) le_top (M := unit X) (1 : Γ(X, ⊤)) =
        (1 : Γ(X, U i)) := map_one (X.presheaf.map (homOfLE le_top).op).hom
    rw [hOne, ← LinearMap.map_smul]
    congr 1
    exact (mul_one (g i j)).symm

private theorem chartSurjective {A : CommRingCat.{u}}
    {f : X ⟶ Spec A} {C : StandardCharts (Spec A) n}
    (j : Over.mk f ⟶ projectiveSpace (Spec A) n) (i : Fin (n + 1))
    {U : X.Opens} (h : U = j.left ⁻¹ᵁ C.opens i)
    (G : Finset Γ(X, U))
    (hG : letI := (f.appLE ⊤ U (by simp)).hom.toAlgebra
      Algebra.adjoin Γ(Spec A, ⊤) (G : Set Γ(X, U)) = ⊤)
    (hcoord : ∀ g ∈ G, ∃ k, j.left.appLE (C.opens i) U h.le (C.coord i k) = g) :
    Function.Surjective (j.left.appLE (C.opens i) U h.le) := by
  let base := f.appLE ⊤ U (by simp)
  let c := j.left.appLE (C.opens i) U h.le
  letI : Algebra Γ(Spec A, ⊤) Γ(X, U) := base.hom.toAlgebra
  let R : Subalgebra Γ(Spec A, ⊤) Γ(X, U) :=
    { c.hom.range with
      algebraMap_mem' := fun x => by
        refine ⟨(projectiveSpace (Spec A) n).hom.appLE ⊤ (C.opens i) (by simp) x, ?_⟩
        change c _ = base x
        rw [← appLE_comp_apply, Over.w j]
        rfl }
  have hle : Algebra.adjoin Γ(Spec A, ⊤) (G : Set Γ(X, U)) ≤ R :=
    Algebra.adjoin_le (fun g hg => by
      obtain ⟨k, hk⟩ := hcoord g hg
      exact ⟨C.coord i k, hk⟩)
  change Algebra.adjoin Γ(Spec A, ⊤) (G : Set Γ(X, U)) = ⊤ at hG
  rw [hG] at hle
  exact fun g => hle (show g ∈ (⊤ : Subalgebra Γ(Spec A, ⊤) Γ(X, U)) from trivial)

private theorem chartClosed {A : CommRingCat.{u}}
    {f : X ⟶ Spec A} {C : StandardCharts (Spec A) n}
    (j : Over.mk f ⟶ projectiveSpace (Spec A) n) (i : Fin (n + 1))
    {U : X.Opens} (h : U = j.left ⁻¹ᵁ C.opens i) (hU : IsAffineOpen U)
    (hs : Function.Surjective (j.left.appLE (C.opens i) U h.le)) :
    IsClosedImmersion (j.left ∣_ C.opens i) := by
  haveI : IsAffine U.toScheme := hU
  haveI : IsAffine (C.opens i).toScheme :=
    IsAffine.of_isIso (chartIso C i).hom
  have hc : IsClosedImmersion (j.left.resLE (C.opens i) U h.le) := by
    apply IsClosedImmersion.of_surjective_of_isAffine
    change Function.Surjective ((j.left.resLE (C.opens i) U h.le).app ⊤)
    rw [Scheme.Hom.resLE_app_top]
    exact (ConcreteCategory.bijective_of_isIso U.topIso.inv).surjective.comp
      (hs.comp (ConcreteCategory.bijective_of_isIso (C.opens i).topIso.hom).surjective)
  simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using
    (j.left.resLE_congr h.le rfl h @IsClosedImmersion).mp hc

private theorem onePower {A : CommRingCat.{u}} (f : X ⟶ Spec A)
    [LocallyOfFiniteType f] [CompactSpace X] (L : LineBundle X) (hL : IsAmple L) :
    ∃ (m : ℕ) (_ : 0 < m) (n : ℕ) (C : StandardCharts (Spec A) n)
      (p : Tuple X n) (j : Over.mk f ⟶ projectiveSpace (Spec A) n),
      p.line.val = tensorPower L.val m ∧ HasChartCoordinates C p j ∧ IsImmersion j.left := by
  classical
  letI : QuasiSeparatedSpace X :=
    LineBundles.ampleOpenCoverQuasiSeparated X L
      (fun x => by
        obtain ⟨U, hU⟩ := hL.isOpenCover.exists_mem x
        exact ⟨U.val, U.property, hU⟩)
  obtain ⟨ι, inst, r, hr, s, hsAff, hsCover⟩ := sameDegreeCover L hL
  letI : Fintype ι := inst
  let U (i : ι) := nonvanishing (s i)
  let base (i : ι) := f.appLE ⊤ (U i) (by simp)
  have fg (i : ι) :
      ∃ G : Finset Γ(X, U i), letI := (base i).hom.toAlgebra
        Algebra.adjoin Γ(Spec A, ⊤) (G : Set Γ(X, U i)) = ⊤ :=
    (LocallyOfFiniteType.finiteType_appLE (f := f) (isAffineOpen_top _) (hsAff i) (by simp)).out
  choose G hG using fg
  let κ (i : ι) := {g : Γ(X, U i) // g ∈ G i}
  letI (i : ι) : Fintype (κ i) := (G i).fintypeCoeSort
  obtain ⟨N, hN, t, w, ht, hw⟩ := clearedRatios (κ := κ) L r s (fun _ g => g.val)
  let J := ι ⊕ Σ i, κ i
  let n := Fintype.card J
  let e : Option J ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simp [n])
  let i₀ (i : ι) := e (some (Sum.inl i))
  let i₁ (i : ι) (g : κ i) := e (some (Sum.inr ⟨i, g⟩))
  let M : LineBundle X := ⟨tensorPower L.val (N * r), tensorPower_isLineBundle L _⟩
  let sections (k : Fin (n + 1)) : Section M.val ⊤ :=
    match e.symm k with
    | none => 0
    | some (.inl i) => t i
    | some (.inr ⟨i, g⟩) => w i g
  have hsec₀ (i : ι) : sections (i₀ i) = t i := by simp [sections, i₀]
  have hsec₁ (i : ι) (g : κ i) : sections (i₁ i g) = w i g := by simp [sections, i₁]
  have hcover : (⨆ k, nonvanishing (sections k)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := (IsOpenCover.mk hsCover).exists_mem x
    exact Opens.mem_iSup.mpr ⟨i₀ i, by simpa only [hsec₀, ht] using hi⟩
  let p : Tuple X n := ⟨M, sections, generates_of_cover M sections hcover⟩
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec A) n
  obtain ⟨j, hj, _⟩ := RepresentableProjectivePoints.chartMap C (Over.mk f) p
  refine ⟨N * r, Nat.mul_pos hN hr, n, C, p, j, rfl, hj, ?_⟩
  have hU (i : ι) : U i = j.left ⁻¹ᵁ C.opens (i₀ i) :=
    ((ht i).symm.trans (congrArg nonvanishing (hsec₀ i).symm)).trans (hj (i₀ i)).choose
  haveI : MorphismProperty.RespectsRight @IsImmersion @IsOpenImmersion :=
    ⟨fun i hi g hg => IsImmersion.comp g i⟩
  apply IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsImmersion) (fun i => C.opens (i₀ i))
  · rintro _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := (IsOpenCover.mk hsCover).exists_mem x
    exact Opens.mem_iSup.mpr ⟨i, show x ∈ j.left ⁻¹ᵁ C.opens (i₀ i) from hU i ▸ hi⟩
  · intro i
    have hsurj := chartSurjective j (i₀ i) (hU i) (G i) (hG i) ?_
    · have hc : IsClosedImmersion (j.left ∣_ C.opens (i₀ i)) :=
        chartClosed j (i₀ i) (hU i) (hsAff i) hsurj
      infer_instance
    · intro g hg
      refine ⟨i₁ i ⟨g, hg⟩, ?_⟩
      apply coefficient_injective p (i₀ i) (W := U i) ?_
      · have heq := coordinate_on_smaller (hj) (i₀ i) (i₁ i ⟨g, hg⟩) (hU i).le
        change restrictModule (V := U i) le_top (sections (i₁ i ⟨g, hg⟩)) =
          _ • restrictModule (V := U i) le_top (sections (i₀ i)) at heq
        rw [hsec₀, hsec₁, hw] at heq
        change _ • restrictModule (V := U i) le_top (sections (i₀ i)) =
          g • restrictModule (V := U i) le_top (sections (i₀ i))
        rw [hsec₀]
        exact heq.symm
      · change U i ≤ nonvanishing (sections (i₀ i))
        rw [hsec₀, ht]

/-- Large powers give immersions via the products of the sections of one
immersive power with generators of the remaining power. -/
theorem eventualProjectiveImmersion : EventualProjectiveImmersion.{u} := by
  intro A _ X f _ _ L
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  intro hL
  obtain ⟨r, hr, a, C, p, j, hp, hj, hjImm⟩ := onePower f L hL
  obtain ⟨d, hd, hgen⟩ := AmplePowerGlobalGeneration.eventualGlobalGeneration X L hL
  refine ⟨r + d, by omega, fun m hm => ?_⟩
  obtain ⟨b, s, hs⟩ := hgen (m - r) (by omega)
  let K : LineBundle X := ⟨tensorPower L.val (m - r), tensorPower_isLineBundle L _⟩
  obtain ⟨q, hq⟩ := padSections K b s hs
  have hq' : q.line.val = tensorPower L.val (m - r) := congrArg Subtype.val hq
  obtain ⟨D⟩ := RelativeProjectiveSpace.standardCharts (Spec A) b
  obtain ⟨k, hk, _⟩ := RepresentableProjectivePoints.chartMap D (Over.mk f) q
  obtain ⟨E⟩ := RelativeProjectiveSpace.standardCharts (Spec A) (dimension a b)
  obtain ⟨_, _, _, g, _, _, _, _, hg⟩ := SegreClosedImmersion.construction C D E
  let M : LineBundle X := ⟨tensorPower L.val m, tensorPower_isLineBundle L _⟩
  let e : tensor p.line.val q.line.val ≅ M.val :=
    eqToIso (congrArg₂ tensor hp hq') ≪≫ LineBundles.tensorPowerAddIso L.val r (m - r) ≪≫
      eqToIso (congrArg (tensorPower L.val) (show r + (m - r) = m by omega))
  let t (i : Fin (dimension a b + 1)) : Section M.val ⊤ :=
    e.hom.app ⊤ (tensorSection p.line.val q.line.val ⊤
      (p.sectionAt ((index a b).symm i).1) (q.sectionAt ((index a b).symm i).2))
  have ht : (⨆ i, nonvanishing (t i)) = ⊤ :=
    product_sections_cover (T := Over.mk f) p q (L := M) e
  let z : Tuple X (dimension a b) :=
    ⟨M, t, generates_of_cover M t ht⟩
  let l : Over.mk f ⟶ projectiveSpace (Spec A) (dimension a b) := pairMap j k ≫ g
  have hz : HasChartCoordinates E z l := by
    refine chartCoordinates_product (T := Over.mk f) (r := z) hj hk hg e ?_
    intro w
    change t (index a b w) = _
    simp only [t, Equiv.symm_apply_apply]
    rfl
  haveI : IsImmersion ((pairMap j k).left ≫ pr₁ (Spec A) a b) :=
    (pairMap_fst j k).symm ▸ hjImm
  haveI : IsImmersion (pairMap j k).left :=
    IsImmersion.of_comp _ (pr₁ (Spec A) a b)
  haveI : IsClosedImmersion g.left := SegreClosedImmersion.closedImmersion C D E g hg
  have hl : IsImmersion l.left := IsImmersion.comp (pairMap j k).left g.left
  obtain ⟨Q, hQ, hQcoord⟩ := RepresentableProjectivePoints.universalTuple
    (Spec A) (dimension a b) E
  refine ⟨dimension a b, E, Q, z, l, rfl, hQ, pullback_of_chartCoordinates hQcoord hz,
    hz, hl, fun hf => ?_⟩
  haveI : IsProper (Over.mk f).hom := hf
  exact proper_immersion_isClosed l

end

end SchemeFoundations.AmpleProjectiveImmersion
