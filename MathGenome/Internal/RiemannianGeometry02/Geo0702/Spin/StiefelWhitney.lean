import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.StiefelWhitney
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFormula
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.VectorBundle.Constructions

set_option autoImplicit false
set_option linter.checkUnivs false

noncomputable section

namespace Geo0702.Spin.StiefelWhitney

open CategoryTheory Bundle TopologicalSpace Topology Set
open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Spin.Projectivization (MetricBundle)
open Specs.Geo0702.Spin.ProjectiveFormula
open Specs.Geo0702.Spin.StiefelWhitney hiding coefficients w
open Specs.Geo0702.Spin.Lines (Sign dual liftTransitions FramePrincipalType FramePrincipalFormula)
open Specs.Geo0702.Spin.OrientationClass (w1)
open P202Specs.CupProduct (H hPullback NaturalCohomologyRing CohomologyRing)
open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.SmallChainHomology (OpenCover)
open Geo0702.Augmentation.Spec (GoodCover)
open P202Specs.CohomologyPairs (ordinaryCochains ordinaryCohomologyFunctor)

universe u v v' z z'

abbrev coefficients : coefficientsType := @Specs.Geo0702.Spin.StiefelWhitney.coefficients
abbrev w : wType := @Specs.Geo0702.Spin.StiefelWhitney.w

section Geometry

open private Frames toFrames continuous_toFrames toFrames_antipodal
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.ProjectiveFibre
open private sign_cases from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Lines
open private covering from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.OrientationClass

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  (B : MetricBundle m ι E) {κ : Type (max u v)} (T : B.TautologicalPresentation κ)

private theorem negSign_ne_one : (ULift.up (-1 : Sign) : ULift.{u} Sign) ≠ 1 := by
  intro he
  have h := congrArg (fun x : ULift.{u} Sign => (x.down : ℝ)) he
  change (-1 : ℝ) = 1 at h
  norm_num at h

private theorem toFrames_bijective : Function.Bijective (toFrames B T) := by
  constructor
  · intro p q h
    have hq : B.quotient p = B.quotient q := congrArg TotalSpace.proj h
    rcases (show p = q ∨ p = B.antipodal q from Quotient.exact hq) with e | e
    · exact e
    · exfalso
      rw [e, toFrames_antipodal] at h
      have h' := congrArg (fun p : Frames B T => (show ULift.{u} Sign from p.2)) h
      exact negSign_ne_one (mul_left_cancel (h'.trans (mul_one _).symm))
  · rintro ⟨l, g⟩
    obtain ⟨p, hp⟩ := (Geo0702.Spin.Projectivization.openQuotient B).surjective l
    obtain h | h := sign_cases ((show ULift.{u} Sign from (toFrames B T p).2)⁻¹ * (show ULift.{u} Sign from g)).down
    · refine ⟨p, ?_⟩
      have hs := congrArg (fun x : Sign => (ULift.up x : ULift.{u} Sign)) h
      change (show ULift.{u} Sign from (toFrames B T p).2)⁻¹ * (show ULift.{u} Sign from g) = 1 at hs
      have hg := eq_of_inv_mul_eq_one hs
      exact congrArg₂ (fun l (g : ULift.{u} Sign) => (⟨l, g⟩ : Frames B T)) hp hg
    · refine ⟨B.antipodal p, ?_⟩
      have hs := congrArg (fun x : Sign => (ULift.up x : ULift.{u} Sign)) h
      change (show ULift.{u} Sign from (toFrames B T p).2)⁻¹ * (show ULift.{u} Sign from g) = ULift.up (-1 : Sign) at hs
      rw [toFrames_antipodal]
      exact congrArg₂ (fun l (g : ULift.{u} Sign) => (⟨l, g⟩ : Frames B T)) hp
        (eq_mul_of_inv_mul_eq hs).symm

private def unitFrameHomeomorph
    (D : FramePrincipalType (liftTransitions T.transitions))
    (hD : FramePrincipalFormula (liftTransitions T.transitions) D) :
    B.UnitVectors ≃ₜ Frames B T := by
  have hc := continuous_toFrames B T
  have hb := toFrames_bijective B T
  have hcover : IsLocalHomeomorph D.proj := (covering D).isLocalHomeomorph
  have he : D.proj ∘ toFrames B T = B.quotient := funext fun p => hD.1 (toFrames B T p)
  have hq := Geo0702.Spin.Projectivization.openQuotient B
  have hlocal : IsLocalHomeomorph B.quotient := by
    apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
    intro p
    obtain ⟨V, hV, hp, hi⟩ := hcover.isLocallyInjective (toFrames B T p)
    let U := toFrames B T ⁻¹' V
    have hU : IsOpen U := hV.preimage hc
    refine ⟨U, hU.mem_nhds hp, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hq.continuous.comp continuous_subtype_val) ?_ (hq.isOpenMap.comp hU.isOpenMap_subtype_val)⟩
    intro a b hab
    apply Subtype.ext
    apply hb.1
    apply hi a.2 b.2
    exact (congrFun he a.val).trans (hab.trans (congrFun he b.val).symm)
  exact (IsLocalHomeomorph.of_comp (he.symm ▸ hlocal) hcover hc).toHomeomorphOfBijective hb

variable {X : Type u} [TopologicalSpace X] {κ' : Type v'} {F : X → Type u}
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)]
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) F)]
  {A : MetricBundle m κ' F} {f : C(X, Y)}

private def unitMap (g : MetricBundleMap A B f) : C(A.UnitVectors, B.UnitVectors) :=
  ⟨fun p => ⟨⟨f p.val.proj, g.fiber p.val.proj p.val.2⟩, (g.isometry _ _ _).trans p.2⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem unitMap_antipodal (g : MetricBundleMap A B f) (p : A.UnitVectors) :
    unitMap B g (A.antipodal p) = B.antipodal (unitMap B g p) := by
  apply Subtype.ext
  exact congrArg (fun q => (⟨f p.val.proj, q⟩ : TotalSpace (Euclidean (m + 1)) E)) (map_neg _ _)

private def projectiveMap (g : MetricBundleMap A B f) :
    C(A.Space, B.Space) :=
  ⟨Quotient.lift (B.quotient ∘ unitMap B g) (by
      rintro p q (e | e)
      · rw [e]
      · rw [e]
        exact Quotient.sound (Or.inr (unitMap_antipodal B g q))),
    (Geo0702.Spin.Projectivization.openQuotient A).isQuotientMap.continuous_iff.mpr
      ((Geo0702.Spin.Projectivization.openQuotient B).continuous.comp (unitMap B g).continuous)⟩

private theorem projective_square (g : MetricBundleMap A B f) :
    TopCat.ofHom (projectiveMap B g) ≫ projection B = projection A ≫ TopCat.ofHom f := by
  ext p
  induction p using Quotient.ind
  rfl

private theorem dualClass_natural (g : MetricBundleMap A B f)
    {τ : Type (max u v')} (S : A.TautologicalPresentation τ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (L : FramePrincipalType (liftTransitions (dual S.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (hL : FramePrincipalFormula (liftTransitions (dual S.transitions)) L) :
    w1 L = hPullback F₂ (TopCat.ofHom (projectiveMap B g)) 1 (w1 D) := by
  obtain ⟨D', hD'⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions T.transitions)
  obtain ⟨L', hL'⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions S.transitions)
  let e := unitFrameHomeomorph A S L' hL'
  let G : C(Frames A S, Frames B T) :=
    ⟨toFrames B T ∘ unitMap B g ∘ e.symm,
      (continuous_toFrames B T).comp ((unitMap B g).continuous.comp e.symm.continuous)⟩
  have he (p : A.UnitVectors) : e p = toFrames A S p := rfl
  have hG (p : A.UnitVectors) : G (e p) = toFrames B T (unitMap B g p) := by
    change toFrames B T (unitMap B g (e.symm (e p))) = _
    rw [e.symm_apply_apply]
  have hact (p : A.UnitVectors) :
      L'.action.act (e p) (ULift.up (-1 : Sign)) = e (A.antipodal p) := by
    rw [he, he, hL'.2.1, toFrames_antipodal]
  have hn := Geo0702.Spin.OrientationClass.natural (projectiveMap B g) D' L' G
    (by
      intro q
      obtain ⟨p, rfl⟩ := e.surjective q
      rw [hG, he, hD'.1, hL'.1]
      rfl)
    (by
      intro q s
      obtain ⟨p, rfl⟩ := e.surjective q
      rcases sign_cases s.down with hs | hs
      · have : s = 1 := ULift.ext hs
        rw [this, L'.action.act_one, D'.action.act_one]
      · have : s = ULift.up (-1 : Sign) := ULift.ext hs
        rw [this, hact, hG, hG, unitMap_antipodal, toFrames_antipodal, hD'.2.1])
  rw [Geo0702.Spin.OrientationClass.dual S.transitions L' L hL' hL,
    Geo0702.Spin.OrientationClass.dual T.transitions D' D hD' hD]
  exact hn

end Geometry


section Cohomology

private theorem pullback_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ)
    (a : H F₂ Z k) : hPullback F₂ (f ≫ g) k a = hPullback F₂ f k (hPullback F₂ g k a) := by
  simp only [hPullback, op_comp, Functor.map_comp, ModuleCat.hom_comp]
  rfl

private theorem pullback_id {X : TopCat.{u}} (k : ℕ) (a : H F₂ X k) :
    hPullback F₂ (𝟙 X) k a = a := by
  simp only [hPullback, op_id]
  rw [(ordinaryCohomologyFunctor F₂ F₂ (k : ℤ)).map_id]
  rfl

private theorem cast_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) {k l : ℤ} (e : k = l)
    (a : Geo0702.Cohomology.Spec.Absolute F₂ Y k) :
    cast (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ X d : Type u)) e)
        (Geo0702.Cohomology.Spec.pullback F₂ f k a) =
      Geo0702.Cohomology.Spec.pullback F₂ f l
        (cast (congrArg (fun d : ℤ => (Geo0702.Cohomology.Spec.Absolute F₂ Y d : Type u)) e) a) := by
  cases e
  rfl

private theorem cast_hPullback {X Y : TopCat.{u}} (f : X ⟶ Y) {k l : ℕ} (e : k = l)
    (a : H F₂ Y k) :
    hPullback F₂ f l (cast (congrArg (H F₂ Y) e) a) =
      cast (congrArg (H F₂ X) e) (hPullback F₂ f k a) := by
  cases e
  rfl

private theorem product_natural {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ : NaturalCohomologyRing.{0,u} F₂) (p q : ℕ) (a : H F₂ Y p) (b : H F₂ Y q) :
    hPullback F₂ f (p+q) ((μ.ring Y).product p q a b) =
      (μ.ring X).product p q (hPullback F₂ f p a) (hPullback F₂ f q b) :=
  P202.CupProduct.represented_product_natural F₂
    (fun X => (μ.ring X).product) (fun X => (μ.ring X).represents) f p q a b

private theorem term_natural {P Q X Y : TopCat.{u}} (p : P ⟶ X) (q : Q ⟶ Y)
    (f : X ⟶ Y) (g : P ⟶ Q) (h : g ≫ q = p ≫ f)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ Q 1) (k j : ℕ)
    (a : Coefficient Y k j) :
    hPullback F₂ g k (term q μ x k j a) =
      term p μ (hPullback F₂ g 1 x) k j (Geo0702.Cohomology.Spec.pullback F₂ f _ a) := by
  unfold term
  by_cases hj : j ≤ k
  · simp only [dite_eq_left hj]
    rw [cast_hPullback g (Nat.sub_add_cancel hj), product_natural, P202.Cohomology.RealProjectiveRing.cupPower_natural]
    have e : (k : ℤ) - j = ((k-j : ℕ) : ℤ) := by omega
    rw [cast_pullback f e]
    have comm (b : H F₂ Y (k-j)) :
        hPullback F₂ g (k-j) (hPullback F₂ q (k-j) b) =
          hPullback F₂ p (k-j) (hPullback F₂ f (k-j) b) := by
      rw [← pullback_comp, ← pullback_comp, h]
    rw [comm]
    rfl
  · simp [hj]

private theorem formula_natural {P Q X Y : TopCat.{u}} (p : P ⟶ X) (q : Q ⟶ Y)
    (f : X ⟶ Y) (g : P ⟶ Q) (h : g ≫ q = p ≫ f)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ Q 1) (r k : ℕ)
    (a : ∀ j : Fin r, Coefficient Y k j.val) :
    hPullback F₂ g k (formula q μ x r k a) =
      formula p μ (hPullback F₂ g 1 x) r k
        (fun j => Geo0702.Cohomology.Spec.pullback F₂ f _ (a j)) := by
  simp only [formula, map_sum]
  exact Finset.sum_congr rfl fun j _ => term_natural p q f g h μ x k j (a j)

private theorem product_eq {X : TopCat.{u}} (C D : CohomologyRing F₂ X) (p q : ℕ)
    (a : H F₂ X p) (b : H F₂ X q) : C.product p q a b = D.product p q a b := by
  obtain ⟨a, rfl⟩ := P202.CupProduct.classMap_surjective F₂ X p a
  obtain ⟨b, rfl⟩ := P202.CupProduct.classMap_surjective F₂ X q b
  obtain ⟨c, hc, hp⟩ := C.represents p q a b
  obtain ⟨d, hd, hq⟩ := D.represents p q a b
  exact hp.trans ((congrArg _ (P202.CupProduct.cocycleValue_injective F₂ X (p+q)
    (hc.trans hd.symm))).trans hq.symm)

private theorem power_eq {X : TopCat.{u}} (C D : CohomologyRing F₂ X) (x : H F₂ X 1)
    (n : ℕ) : cupPower C x n = cupPower D x n := by
  induction n with
  | zero =>
      obtain ⟨c, hc, hp⟩ := C.unit_represents
      obtain ⟨d, hd, hq⟩ := D.unit_represents
      exact hp.trans ((congrArg _ (P202.CupProduct.cocycleValue_injective F₂ X 0
        (hc.trans hd.symm))).trans hq.symm)
  | succ n ih =>
      change C.product n 1 (cupPower C x n) x = D.product n 1 (cupPower D x n) x
      rw [ih, product_eq C D]

private theorem formula_ring_eq {X Y : TopCat.{u}} (f : X ⟶ Y)
    (μ ν : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (r k : ℕ)
    (a : ∀ j : Fin r, Coefficient Y k j.val) :
    formula f μ x r k a = formula f ν x r k a := by
  apply Finset.sum_congr rfl
  intro j _
  unfold term
  split
  · dsimp only
    rw [power_eq (μ.ring X) (ν.ring X), product_eq (μ.ring X) (ν.ring X)]
  · rfl

end Cohomology

section Relation

variable {Y : Type u} [TopologicalSpace Y] {ι : Type v} {E : Y → Type u}
  [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  (B : MetricBundle m ι E)

private def identityMap : MetricBundleMap B B (ContinuousMap.id Y) where
  fiber _ := LinearEquiv.refl _ _
  isometry _ _ _ := rfl
  continuous := continuous_id

private theorem dualClass_independent {κ τ : Type (max u v)}
    (T : B.TautologicalPresentation κ) (S : B.TautologicalPresentation τ)
    (D : FramePrincipalType (liftTransitions (dual T.transitions)))
    (L : FramePrincipalType (liftTransitions (dual S.transitions)))
    (hD : FramePrincipalFormula (liftTransitions (dual T.transitions)) D)
    (hL : FramePrincipalFormula (liftTransitions (dual S.transitions)) L) :
    w1 L = w1 D := by
  have h := dualClass_natural B T (identityMap B) S D L hD hL
  have he : TopCat.ofHom (projectiveMap B (identityMap B)) = 𝟙 (TopCat.of B.Space) := by
    ext p
    induction p using Quotient.ind
    rfl
  rwa [he, pullback_id] at h

theorem uniqueRelation : UniqueRelation.{u,v,z} := by
  intro Y _ _ _ ι E _ _ m _ B α _ U hU
  obtain ⟨_, T⟩ := Geo0702.Spin.Projectivization.tautologicalPresentation B
  obtain ⟨D, hD⟩ := Geo0702.Spin.Lines.realizeFrames
    (liftTransitions (dual T.transitions))
  obtain ⟨μ⟩ := P202.CupProduct.cohomologyRing.{0,u} F₂
  have bij := Geo0702.Spin.ProjectiveFormula.projectiveBundleFormula B T D hD U hU μ (m+1)
  obtain ⟨a, ha⟩ := bij.2 (-cupPower (μ.ring (TopCat.of B.Space)) (w1 D) (m+1))
  have hR : SatisfiesRelation B a := by
    intro κ S L hL ν
    rw [dualClass_independent B T S D L hD hL]
    rw [← power_eq (μ.ring (TopCat.of B.Space)) (ν.ring (TopCat.of B.Space)),
      ← formula_ring_eq (projection B) μ ν, ha, add_neg_cancel]
  have hex : ∃ a, SatisfiesRelation B a := ⟨a, hR⟩
  have hw : SatisfiesRelation B (coefficients B) := by
    classical
    change SatisfiesRelation B (if h : ∃ a, SatisfiesRelation B a then Classical.choose h else 0)
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  refine ⟨hw, fun b hb => bij.1 ?_⟩
  exact add_left_cancel ((hb T D hD μ).trans (hw T D hD μ).symm)

end Relation

theorem pullbackNatural : PullbackNatural.{u,v,v',z,z'} := by
  intro X Y _ _ _ _ _ _ m κ ι F E _ _ _ _ _ _ A B f α _ β _ U V g hU hV i hi hir
  obtain ⟨hRA, hUA⟩ := uniqueRelation A U hU
  obtain ⟨hRB, _⟩ := uniqueRelation B V hV
  let a : Coefficients (TopCat.of X) (m+1) :=
    fun j => Geo0702.Cohomology.Spec.pullback F₂ (TopCat.ofHom f) _ (coefficients B j)
  have ha : SatisfiesRelation A a := by
    intro τ S L hL μ
    obtain ⟨_, T⟩ := Geo0702.Spin.Projectivization.tautologicalPresentation B
    obtain ⟨D, hD⟩ := Geo0702.Spin.Lines.realizeFrames (liftTransitions (dual T.transitions))
    have h := congrArg (hPullback F₂ (TopCat.ofHom (projectiveMap B g)) (m+1))
      (hRB T D hD μ)
    rw [map_add, map_zero, P202.Cohomology.RealProjectiveRing.cupPower_natural,
      formula_natural (projection A) (projection B) (TopCat.ofHom f) _
        (projective_square B g), ← dualClass_natural B T g S D L hD hL] at h
    exact h
  have hw := hUA a ha
  unfold Specs.Geo0702.Spin.StiefelWhitney.w
  rw [← hw]
  exact cast_pullback _ (by
    change ((m+1 : ℕ) : ℤ) - ((m+1-i : ℕ) : ℤ) = (i : ℤ)
    omega) _

theorem isomorphismInvariant : IsomorphismInvariant.{u,v,v',z} := by
  intro Y _ _ _ m κ ι F E _ _ _ _ _ _ A B α _ U g hU i hi hir
  have h := pullbackNatural A B (ContinuousMap.id Y) U U g hU hU i hi hir
  have he : TopCat.ofHom (ContinuousMap.id Y) = 𝟙 (TopCat.of Y) := rfl
  rwa [he, pullback_id] at h

section ActualPullback

open scoped Bundle

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type v} {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
  [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
  (B : MetricBundle m ι E) (f : C(X, Y))

local instance pullbackAddCommGroup (x : X) : AddCommGroup (((f : X → Y) *ᵖ E) x) :=
  inferInstanceAs (AddCommGroup (E (f x)))

/-- The ordinary pullback with the pulled-back fiber metric and the pullback topology. -/
def pullbackMetricBundle : MetricBundle m ι ((f : X → Y) *ᵖ E) where
  chart i := (B.chart i).pullback f
  covers x := B.covers (f x)
  linear i := by
    let := B.linear i
    exact Bundle.Trivialization.pullback_linear (𝕜 := ℝ) (B.chart i) f
  metric x := B.metric (f x)
  symmetric x := B.symmetric (f x)
  positive x := B.positive (f x)
  continuousMetric i := by
    let b : ((B.chart i).pullback f).baseSet → (B.chart i).baseSet :=
      fun x => ⟨f x.val, x.property⟩
    have hb : Continuous b := (f.continuous.comp continuous_subtype_val).subtype_mk _
    have hs (x : ((B.chart i).pullback f).baseSet) (a : Euclidean (m+1)) :
        ((B.chart i).pullback f).symm x.val a = (B.chart i).symm (f x.val) a := by
      let v : ((f : X → Y) *ᵖ E) x.val := (B.chart i).symm (f x.val) a
      have h := ((B.chart i).pullback f).symm_apply_apply_mk x.property v
      have hcoord : (((B.chart i).pullback f) ⟨x.val, v⟩).2 = a := by
        change ((B.chart i) ⟨f x.val, (B.chart i).symm (f x.val) a⟩).2 = a
        exact congrArg Prod.snd ((B.chart i).apply_mk_symm (b x).property a)
      rwa [hcoord] at h
    simp only [hs]
    exact (B.continuousMetric i).comp (hb.prodMap continuous_id)

private def canonicalPullbackMap : MetricBundleMap (pullbackMetricBundle B f) B f where
  fiber _ := LinearEquiv.refl _ _
  isometry _ _ _ := rfl
  continuous := Pullback.continuous_lift (Euclidean (m+1)) E f

/-- Naturality for Mathlib's pullback of the fiber family, with its standard total-space topology. -/
theorem w_pullback [MetrizableSpace X] [LocallyPathConnectedSpace X]
    [MetrizableSpace Y] [LocallyPathConnectedSpace Y]
    {α : Type z} [LinearOrder α] {β : Type z'} [LinearOrder β]
    (U : OpenCover (TopCat.of X) α) (V : OpenCover (TopCat.of Y) β)
    (hU : GoodCover U) (hV : GoodCover V) (i : ℕ) (hi : 0 < i) (hir : i ≤ m+1) :
    w (pullbackMetricBundle B f) i hi hir = hPullback F₂ (TopCat.ofHom f) i (w B i hi hir) :=
  pullbackNatural _ _ f U V (canonicalPullbackMap B f) hU hV i hi hir

end ActualPullback

end Geo0702.Spin.StiefelWhitney
