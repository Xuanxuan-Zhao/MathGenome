import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiAffineCuts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiThom
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiRational
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiLength
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCartier
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCapGerm
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiOrientationGerm
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiBranchParameters
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiDiagonalGerm
import Batteries.Tactic.OpenPrivate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set Topology
open P202Specs P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open GeoVolumeTwo.Analytification SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
namespace GeoVolumeTwo.Betti.DiagonalGerm
open Fundamental GeoVolumeTwo.Betti.Dual Rational Comparison AffineCuts
variable {X U V Y Z T : Variety} {n d : ℕ}

/- The reduced closure and a reduced closed presentation of the same image agree. Restrict the resulting isomorphism to D. -/
open Scheme.IdealSheafData in
lemma partOpen (P B : Variety) (D : P.left.Opens) (q : P.left)
    (i : B.left ⟶ P.left) [IsClosedImmersion i] [IsReduced B.left]
    (e : i ≫ P.hom = B.hom) (hr : range i = closure {q}) :
    ∃ a : part P D q ⟶ B, IsOpenImmersion a.left ∧ a.left ≫ i = (into P D q).left ∧
      ∀ t : B.left, i t ∈ D → t ∈ range a.left := by
  let j := reducedClosureι q
  have hj : range j = closure {q} := by
    unfold j
    rw [range_subschemeι, reducedClosureIdeal, coe_support_vanishingIdeal]
    rfl
  have := SchemeFoundations.ChowCycleGroups.reducedClosureIntegral q
  have hk : i.ker ≤ j.ker := by
    rw [← map_bot j,le_map_iff_comap_le,le_bot_iff,← support_eq_top_iff,support_comap]
    apply top_unique
    intro z _
    apply i.range_subset_ker_support
    rw [hr,← hj]
    exact mem_range_self _
  let f := IsClosedImmersion.lift i j hk
  have hf : f ≫ i = j := IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (f ≫ i) := by rw [hf]; unfold j; infer_instance
  have : IsClosedImmersion f := IsClosedImmersion.of_comp f i
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨s,hs⟩ := (show i t ∈ range j by rw [hj,← hr]; exact mem_range_self t)
    exact ⟨s,i.isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply,hf,hs])⟩
  have : Surjective f := (surjective_iff _).mpr hs
  have : IsIso f := isIso_of_isClosedImmersion_of_surjective f
  let l := (j ⁻¹ᵁ D).ι
  let a : part P D q ⟶ B := Over.homMk (l ≫ f) (by
    rw [← e,Category.assoc,← Category.assoc f,hf]; rfl)
  refine ⟨a,inferInstanceAs (IsOpenImmersion (l ≫ f)),?_,?_⟩
  · change (l ≫ f) ≫ i = _
    rw [Category.assoc,hf]; rfl
  intro t ht
  obtain ⟨s,rfl⟩ := hs t
  rw [← Scheme.Hom.comp_apply,hf] at ht
  exact ⟨⟨s,ht⟩,rfl⟩

section Coordinates
variable {W : Scheme.{0}} (e : W ⟶ affineSpace ℂ n)
def analyticChart : chartSpace e ⟶ A n :=
  Over.homMk (e ≫ (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).inv) (by
    change (_ ≫ _) ≫ (AffineSpace (Fin n) base ↘ base) = _
    rw [Category.assoc,AffineSpace.SpecIso_inv_over]
    rfl)

lemma chart_etale [Etale e] : Etale (analyticChart e).left :=
  inferInstanceAs (Etale (e ≫ (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).inv))

lemma difference_value (x : Points (chartSquare e)) (i : Fin n) :
    value (X := chartSquare e) (sectionDifference e i) x =
    coords n (Analytification.push (analyticChart e) (Analytification.push (chartFirst e) x)) i -
    coords n (Analytification.push (analyticChart e) (Analytification.push (chartSecond e) x)) i := by
  have aux (f : chartSquare e ⟶ chartSpace e) :
      coords n (Analytification.push (analyticChart e) (Analytification.push f x)) i =
      value (X := chartSquare e) ((f.left ≫ e).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin n) ℂ))).inv (MvPolynomial.X i))) x := by
    have h : Analytification.push (analyticChart e) (Analytification.push f x) =
        Analytification.push (f ≫ analyticChart e) x := Category.assoc _ _ _
    rw [h,BranchParameters.coord_push,Over.comp_left]
    change value (X := chartSquare e) ((f.left ≫ e ≫
      (AffineSpace.SpecIso (Fin n) (CommRingCat.of ℂ)).inv).appTop (AffineSpace.coord base i)) x = _
    rw [← Category.assoc,Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord]
  rw [aux,aux]
  simp only [sectionDifference,value,map_sub]

end Coordinates

lemma restricted {P : Variety} {D W : P.left.Opens} (h : D ≤ W)
    (q : P.left) (g : Y.left ⟶ P.left) [IsOpenImmersion g] (hw : W = g ''ᵁ ⊤)
    (l : part P D q ⟶ Y) (hl : l.left ≫ g = (into P D q).left)
    (s : Γ(Y.left,⊤)) :
    l.left.appTop s = sectionOn (P := P) (hw ▸ h : D ≤ g ''ᵁ ⊤) q ((g.appIso ⊤).inv s) := by
  subst W
  have eq := Scheme.Hom.appLE_comp_appLE l.left g (g ''ᵁ ⊤) ⊤ ⊤
    (fun y _ => ⟨y,trivial,rfl⟩) le_rfl
  simp only [hl] at eq
  unfold sectionOn
  rw [← eq,CommRingCat.comp_apply]
  have aux : g.appLE (g ''ᵁ ⊤) ⊤ (fun y _ => ⟨y,trivial,rfl⟩) ((g.appIso ⊤).inv s) = s := by
    rw [← Scheme.Hom.appIso_hom',← CommRingCat.comp_apply,Iso.inv_hom_id]; rfl
  rw [aux]; exact CategoryTheory.congr_fun (Scheme.Hom.appLE_eq_app l.left (U := ⊤)).symm _

def vec {P : Pair.{0}} (f : P ⟶ Thom.origin n) (x : P.space) : E n := f.map x
/- Multiplying the entire tuple by exp(πit) reverses the subtraction order and preserves the complement of the zero section throughout. -/
lemma rotate {P : Pair.{0}} (f g : P ⟶ Thom.origin n) (a : HC (Thom.origin n) (2*n))
    (e : ∀ z, vec g z = -vec f z) :
    pull f (2*n) a = pull g (2*n) a := by
  let m (t : unitInterval) := Complex.exp ((t.val : ℂ) * (Real.pi * Complex.I))
  have hm : Continuous m := by unfold m; fun_prop
  let k (z : unitInterval × P.space) := m z.1 • vec f z.2
  have hv : Continuous (vec f) := f.map.hom.continuous
  have hk : Continuous k := (hm.comp continuous_fst).smul (hv.comp continuous_snd)
  have H : PrismHomotopy.PairHomotopy f g := by
    refine ⟨⟨⟨k,hk⟩,?_,?_⟩,?_⟩
    · intro x
      change k (0,x) = vec f x
      simp [k,m]
    · intro x
      change k (1,x) = vec g x
      rw [e]; simp [k,m,Complex.exp_pi_mul_I]
    · intro t x
      change k (t,x.val) ≠ 0
      intro h
      apply (show vec f x.val ≠ 0 from f.mapsTo x.property)
      funext i
      exact (mul_eq_zero.mp (show m t * vec f x.val i = 0 from congrFun h i)).resolve_left (Complex.exp_ne_zero _)
  apply (Duality.evaluate P (2*n)).injective
  apply LinearMap.ext
  intro z
  change Thom.ev _ _ _ z = Thom.ev _ _ _ z
  rw [Thom.natural_eval,Thom.natural_eval,Cap.push_homotopy H]
open GeoVolumeTwo.ComplexPoints
lemma patch (j : U ⟶ X) (p : U ⟶ A n) (hj : IsOpenImmersion j.left)
    (hp : Etale p.left) (hu : good U) (x : Points U) :
    ∃ V : Set (Points U), IsOpen V ∧ x ∈ V ∧
      IsOpenEmbedding (fun y : V => Analytification.push j y.val) ∧
      IsOpenEmbedding (fun y : V => coords n (Analytification.push p y.val)) := by
  have : Fact (good U) := ⟨hu⟩
  have h := Holomorphic.Descent.etale_topology p hp
  obtain ⟨a,hx,ha⟩ := h x
  refine ⟨a.source,a.open_source,hx,(ComplexPoints.openMaps j hj).comp
    a.open_source.isOpenEmbedding_subtypeVal,?_⟩
  apply (affineComparison n).isOpenEmbedding.comp
  convert a.isOpenEmbedding_restrict using 1
  funext t
  exact congrFun ha t.val

def testPair {B : Type} [TopologicalSpace B] (τ : B → E n) : Pair :=
  ⟨TopCat.of B,{y | τ y ≠ 0}⟩

/- Use one injective coordinate neighbourhood for both projections. Its preimages determine an analytic open on the root. -/
lemma squarePatch {B : Type} [TopologicalSpace B]
    (f g : B → Points U) (hf : Continuous f) (hg : Continuous g)
    (j : U ⟶ X) (p : U ⟶ A n) (hj : IsOpenImmersion j.left)
    (hp : Etale p.left) (hu : good U) (x : B) (he : g x = f x)
    (M : Model X (full X)) (hm : ∀ t, M.incl t = t)
    (a : HC (Thom.origin n) (2*n)) (u : HC (Thom.diag (Points X)) (2*n))
    (hc : Thom.coordinates M a u)
    (τ : B → E n) (ht : ∀ y, τ y =
      coords n (Analytification.push p (f y)) - coords n (Analytification.push p (g y))) :
    ∃ O : Set B, IsOpen O ∧ x ∈ O ∧
      (∀ y ∈ O, (Analytification.push j (g y) = Analytification.push j (f y) ↔ τ y = 0)) ∧
      ∀ (Q : Pair.{0}) (r : Q ⟶ Thom.diag (Points X)) (t : Q ⟶ Thom.origin n)
        (l : Q.space → O), Continuous l →
        (∀ z, r.map z = (Analytification.push j (f (l z)),Analytification.push j (g (l z)))) →
        (∀ z, t.map z = τ (l z)) → pull r (2*n) u = pull t (2*n) a := by
  obtain ⟨V,hV,hx,h₁,h₂⟩ := patch j p hj hp hu (f x)
  let O := f ⁻¹' V ∩ g ⁻¹' V
  let F : O → V := fun z => ⟨f z.val,z.property.1⟩
  let G : O → V := fun z => ⟨g z.val,z.property.2⟩
  let i : V → Points X := fun y => M.incl (Analytification.push j y.val)
  let k : V → E n := fun y => coords n (Analytification.push p y.val)
  have hi : IsOpenEmbedding i := by simp only [i,hm]; exact h₁
  refine ⟨O,(hV.preimage hf).inter (hV.preimage hg),⟨hx,show g x ∈ V by rw [he]; exact hx⟩,?_,?_⟩
  · intro y hy
    rw [ht,sub_eq_zero]
    exact (h₁.injective.eq_iff (a := G ⟨y,hy⟩) (b := F ⟨y,hy⟩)).trans
      (eq_comm.trans h₂.injective.eq_iff.symm)
  intro Q r t l hl hr ht'
  let b : Q ⟶ Thom.diag V :=
    ⟨TopCat.ofHom ⟨fun z => (F (l z),G (l z)),
      ((hf.comp (continuous_subtype_val.comp hl)).subtype_mk _).prodMk
        ((hg.comp (continuous_subtype_val.comp hl)).subtype_mk _)⟩,by
      intro z hz eg
      apply r.mapsTo hz
      rw [hr]
      exact congrArg (fun y : V => Analytification.push j y.val) eg⟩
  have eb : r = b ≫ Thom.square i hi := by
    apply PairMap.ext
    ext z : 1
    rw [hr]
    change _ = (M.incl (Analytification.push j (f (l z))),M.incl (Analytification.push j (g (l z))))
    rw [hm,hm]
  have H : pull (Thom.square i hi) _ u = pull (Thom.difference k h₂) _ a := hc U j p hj hp V hi h₂
  rw [eb,← Cap.pull_comp,H,Cap.pull_comp]
  apply rotate
  intro z
  unfold vec
  rw [ht',ht]
  change k (F (l z)) - k (G (l z)) = -(k (G (l z)) - k (F (l z)))
  rw [neg_sub]

open Cap.Germ
open private chart_cycle chart_comparison transfer_point from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCartier

/- Restrict the algebraic orientation comparison to an arbitrary analytic open by local excision. -/
lemma shrinkOrientation {P Q : Pair.{0}} {M : Model X P} {N : Model Y Q}
    (j : Y ⟶ X) (hj : IsOpenImmersion j.left) (hx : IntegralDim X d)
    (hy : IntegralDim Y d) {z w} (hz : Positive M d z) (hw : Positive N d w)
    {O : Set (Points Y)} (ho : IsOpen O) (x : O) :
    ∃ v : H (localPair O x) (2*d : ℕ),
      Betti.push (localMap _ ((M.embedding.comp (ComplexPoints.openMaps j hj)).comp
        ho.isOpenEmbedding_subtypeVal) x) (2*d : ℕ) v = valueAt M d z (Analytification.push j x.val) ∧
      Betti.push (localMap _ (N.embedding.comp ho.isOpenEmbedding_subtypeVal) x) (2*d : ℕ) v =
        valueAt N d w x.val := by
  have := N.separated
  have : T2Space (Points Y) := N.embedding.toIsEmbedding.t2Space
  obtain ⟨_,h⟩ := orientationGermThm X Y j P Q M N d hx hy hj z w hz hw
  obtain ⟨b,hb,hb'⟩ := h x.val
  obtain ⟨v,rfl⟩ := (local_bij _ ho.isOpenEmbedding_subtypeVal x (2*d : ℕ)).2 b
  rw [Cap.push_comp] at hb hb'
  exact ⟨v,hb,hb'⟩

/- The open part of Z maps to the common support F. Use cap locality on the ambient patch and compare the two output germs via this open embedding. -/
lemma transfer {D E : Cap.Data} (hd : Cap.Good D) (he : Cap.Good E)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (M : Model X D.rightPair) (N : Model Y E.rightPair)
    (R : Model Z (Cap.out E)) (B : Model T (full T))
    (j : Y ⟶ X) (hj : IsOpenImmersion j.left) (i : Z ⟶ Y)
    (k : Z ⟶ T) (hk : IsOpenImmersion k.left)
    (l : full T ⟶ Cap.out D) (hl : Function.Injective l.map)
    (hi : ∀ x, (R.incl x).val = N.incl (Analytification.push i x))
    (track : ∀ x, (l.map (B.incl (Analytification.push k x))).val =
      M.incl (Analytification.push j (Analytification.push i x)))
    (hx : IntegralDim X (d+n)) (hy : IntegralDim Y (d+n))
    (ht : IntegralDim T d) (hz : IntegralDim Z d)
    {u v w z} (ou : Positive M (d+n) u) (ov : Positive N (d+n) v)
    (ow : Positive B d w) (oz : Positive R d z)
    (a : HC (Cap.co D) (2*n)) (b : HC (Cap.co E) (2*n)) (m : ℚ)
    (eq : HEq (c E he (2*n) (2*(d+n) : ℕ) b v) (m • z))
    (O : Set (Points Y)) (ho : IsOpen O)
    (hs : ∀ y ∈ O, M.incl (Analytification.push j y) ∈ D.left ↔ N.incl y ∈ E.left)
    (hab : ∀ (F : Set O) (A : Chart D F) (A' : Chart E F),
      (∀ y, A.f y = M.incl (Analytification.push j y.val)) →
      (∀ y, A'.f y = N.incl y.val) → pull A.back _ a = pull A'.back _ b)
    (x : Points Z) (xo : Analytification.push i x ∈ O)
    (p : D.left) (hp : p.val ∉ D.right) (ep : p.val = M.incl
      (Analytification.push j (Analytification.push i x))) :
    HEq (Betti.push (point (Cap.out D) p hp) (((2*(d+n) : ℕ) : ℤ)-↑(2*n : ℕ))
      (c D hd (2*n) (2*(d+n) : ℕ) a u))
      (Betti.push (point (Cap.out D) p hp) (2*d : ℕ) (m • Betti.push l _ w)) := by
  let F := {y : O | N.incl y.val ∈ E.left}
  let A : Chart D F := ⟨_,(M.embedding.comp (ComplexPoints.openMaps j hj)).comp
    ho.isOpenEmbedding_subtypeVal,fun y => (hs y y.property).symm,fun _ => outside M _⟩
  let A' : Chart E F := ⟨_,N.embedding.comp ho.isOpenEmbedding_subtypeVal,
    fun _ => Iff.rfl,fun _ => outside N _⟩
  let S := Analytification.push i ⁻¹' O
  have hS : IsOpen S := ho.preimage (ComplexPoints.continuousMaps i)
  let t : S := ⟨x,xo⟩
  let G : S → F := fun y => ⟨⟨_,y.property⟩,show N.incl (Analytification.push i y.val) ∈ E.left by
    rw [← hi]; exact (R.incl y.val).property⟩
  have eG (y : S) : R.incl y.val = A'.onF (G y) := Subtype.ext (hi y.val)
  have hG : IsOpenEmbedding G := by
    apply IsOpenEmbedding.of_comp _ A'.onF_open
    rw [show A'.onF ∘ G = R.incl ∘ Subtype.val from funext fun y => (eG y).symm]
    exact R.embedding.comp hS.isOpenEmbedding_subtypeVal
  have eG' (y : S) : l.map (B.incl (Analytification.push k y.val)) = A.onF (G y) :=
    Subtype.ext (track y.val)
  obtain ⟨v₀,h₁,h₂⟩ := shrinkOrientation j hj hx hy ou ov ho (G t).val
  obtain ⟨u₀,hu₁,hu₂⟩ := localityThm L c hc D E hd he _ F A A' (G t) (2*n)
    (2*(d+n) : ℕ) a b u v v₀ (hab F A A' (fun _ => rfl) (fun _ => rfl)) h₁ h₂
  obtain ⟨w₀,hw₁,hw₂⟩ := shrinkOrientation k hk ht hz ow oz hS t
  have : T2Space (Cap.out E).space := R.separated
  refine transfer_point (P := Cap.out D) (x := A.onF (G t)) (Subtype.ext ep.symm) (A.away _) hp ?_
  refine chart_comparison (P := Cap.out D) (Q := Cap.out E) (G t) A.onF A'.onF
    A.onF_open A'.onF_open (A.away _) (A'.away _) _ (2*d) (by omega)
    u₀ (m • Betti.push (localMap G hG t) (2*d : ℕ) w₀) hu₁ hu₂ ?_ ?_ eq
  · rw [map_smul,map_smul]
    exact congrArg (m • ·) (chart_cycle (i := l)
      ((B.embedding.comp (ComplexPoints.openMaps k hk)).comp hS.isOpenEmbedding_subtypeVal)
      hG A.onF_open (outside B _) (A.away _) eG' (fun _ h => hl h) hw₁)
  · rw [map_smul,map_smul]
    have hv := chart_cycle (P := Cap.out E) (Q := Cap.out E) (i := 𝟙 (Cap.out E))
      (x := t) (m := 2*d) (v := w₀) (w := z) (R.embedding.comp hS.isOpenEmbedding_subtypeVal)
      hG A'.onF_open (outside R _) (A'.away _) eG (fun y e => e) hw₂
    rw [Cap.push_comp (𝟙 (Cap.out E)),Category.id_comp] at hv
    exact congrArg (m • ·) hv

/- Recover the point of the terminal model from the zero tuple and the model image condition. No smoothness of the root at this point is required. -/
lemma compareAt {D E : Cap.Data} (hd : Cap.Good D) (he : Cap.Good E)
    {L : Mixed.{0}} {c : Cap.Operation} (hc : Cap.formula L c)
    (M : Model X D.rightPair) (N : Model Y E.rightPair)
    (R : Model Z (Cap.out E)) (B : Model T (full T))
    (j : Y ⟶ X) (hj : IsOpenImmersion j.left) (i : Z ⟶ Y)
    (k : Z ⟶ T) (hk : IsOpenImmersion k.left)
    (l : full T ⟶ Cap.out D) (hl : Function.Injective l.map)
    (hi : ∀ x, (R.incl x).val = N.incl (Analytification.push i x))
    (track : ∀ x, (l.map (B.incl (Analytification.push k x))).val =
      M.incl (Analytification.push j (Analytification.push i x)))
    (hx : IntegralDim X (d+n)) (hy : IntegralDim Y (d+n))
    (ht : IntegralDim T d) (hz : IntegralDim Z d)
    {u v w z} (ou : Positive M (d+n) u) (ov : Positive N (d+n) v)
    (ow : Positive B d w) (oz : Positive R d z)
    (τ : Points Y → Fundamental.E n) (hτ : ∀ y, N.incl y ∈ E.left ↔ τ y = 0)
    (q : testPair (B := Points Y) τ ⟶ Cap.co E) (t : testPair (B := Points Y) τ ⟶ Thom.origin n)
    (hq : ∀ y, q.map y = N.incl y) (ht' : ∀ y, t.map y = τ y)
    (a : HC (Thom.origin n) (2*n)) (b : HC (Cap.co E) (2*n)) (m : ℚ)
    (hb : pull q _ b = pull t _ a)
    (eq : HEq (c E he (2*n) (2*(d+n) : ℕ) b v) (m • z))
    (J : U ⟶ V) (p : U ⟶ A n) (hJ : IsOpenImmersion J.left) (hp : Etale p.left)
    (hu : good U) (H : Model V (full V)) (hH : ∀ x, H.incl x = x)
    (δ : HC (Thom.diag (Points V)) (2*n)) (hδ : Thom.coordinates H a δ)
    (r : Cap.co D ⟶ Thom.diag (Points V)) (hr : ∀ x, x ∈ D.left ↔ (r.map x).2 = (r.map x).1)
    (f g : Points Y → Points U) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y, r.map (M.incl (Analytification.push j y)) =
      (Analytification.push J (f y),Analytification.push J (g y)))
    (diff : ∀ y, τ y =
      coords n (Analytification.push p (f y)) - coords n (Analytification.push p (g y)))
    (x : D.left) (xo : x.val ∉ D.right) (y : Points Y)
    (ex : x.val = M.incl (Analytification.push j y)) :
    HEq (Betti.push (point (Cap.out D) x xo) (((2*(d+n) : ℕ) : ℤ)-↑(2*n : ℕ))
      (c D hd (2*n) (2*(d+n) : ℕ) (pull r _ δ) u))
      (Betti.push (point (Cap.out D) x xo) (2*d : ℕ) (m • Betti.push l _ w)) := by
  have ee (s : Points Y) : M.incl (Analytification.push j s) ∈ D.left ↔
      Analytification.push J (g s) = Analytification.push J (f s) := by
    rw [hr,hfg]
  have e := (ComplexPoints.openMaps J hJ).injective ((ee y).mp (ex ▸ x.property))
  obtain ⟨O,ho,yo,hs,hpull⟩ := squarePatch f g hf hg J p hJ hp hu y e H hH a δ hδ τ diff
  have zero (s) (h : s ∈ O) := (ee s).trans ((hs s h).trans (hτ s).symm)
  let b' : E.left := ⟨_,(zero y yo).mp (ex ▸ x.property)⟩
  have mem : b' ∈ range R.incl := by rw [R.image]; exact outside N y
  obtain ⟨z',ez⟩ := mem
  have ey : Analytification.push i z' = y :=
    N.embedding.injective ((hi z').symm.trans (congrArg Subtype.val ez))
  refine transfer hd he hc M N R B j hj i k hk l hl hi track hx hy ht hz ou ov ow oz
    _ b m eq O ho zero ?_ z' (ey.symm ▸ yo) x xo (by rw [ey]; exact ex)
  intro F A A' hA hA'
  let Q : Pair := ⟨TopCat.of O,Fᶜ⟩
  let a' : Q ⟶ testPair (B := Points Y) τ :=
    ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun y h e =>
      h ((A'.support y).mpr (by rw [hA']; exact (hτ y.val).mpr e))⟩
  have ek : A'.back = a' ≫ q := by
    apply PairMap.ext
    ext s : 1
    exact (hA' s).trans (hq s.val).symm
  rw [ek,← Cap.pull_comp,hb,Cap.pull_comp,Cap.pull_comp]
  apply hpull Q _ _ (fun z => z) continuous_id
  · intro s
    change r.map (A.f s) = _
    rw [hA]; exact hfg _
  · exact fun s => ht' _

lemma capHEq (c : Cap.Operation) {D : Cap.Data} (h : Cap.Good D)
    (p : ℕ) (a : HC (Cap.co D) p) {j k : ℤ} (e : j = k)
    {x : H D.rightPair j} {y : H D.rightPair k} (he : HEq x y) :
    HEq (c D h p j a x) (c D h p k a y) := by
  subst k; rw [eq_of_heq he]

lemma readHEq {P Q : Pair.{0}} (f : P ⟶ Q) {j k : ℤ} (e : j = k)
    {u : H P j} {v w : H P k} (h : HEq v u)
    (he : HEq (Betti.push f j u) (Betti.push f k w)) :
    Betti.push f k v = Betti.push f k w := by
  subst k
  rw [eq_of_heq h,eq_of_heq he]

abbrev prodV (X Y : Variety) : Variety := Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)
abbrev fstV (X Y : Variety) : prodV X Y ⟶ X := Over.homMk (pullback.fst X.hom Y.hom)
abbrev sndV (X Y : Variety) : prodV X Y ⟶ Y :=
  Over.homMk (pullback.snd X.hom Y.hom) pullback.condition.symm

abbrev diagV (X : Variety) : X ⟶ prodV X X :=
  Over.homMk (pullback.diagonal X.hom) (by simp [prodV])

def encode (X : Variety) (z : Points (prodV X X)) : Points X × Points X :=
  (Analytification.push (fstV X X) z,Analytification.push (sndV X X) z)

lemma encode_inj (X : Variety) : Function.Injective (encode X) :=
  (product_bijective (fstV X X) (sndV X X) (IsPullback.of_hasPullback _ _)).1

lemma encode_diag (x : Points X) : encode X (Analytification.push (diagV X) x) = (x,x) := by
  unfold encode
  rw [← push_comp,← push_comp,
    show diagV X ≫ fstV X X = 𝟙 X from Over.OverMorphism.ext (pullback.diagonal_fst _),
    show diagV X ≫ sndV X X = 𝟙 X from Over.OverMorphism.ext (pullback.diagonal_snd _)]
  exact Prod.ext (Category.comp_id (x : origin ⟶ X)) (Category.comp_id (x : origin ⟶ X))

abbrev mapV (a : U ⟶ X) (b : V ⟶ X) : prodV U V ⟶ prodV X X :=
  Over.homMk (pullback.map U.hom V.hom X.hom X.hom a.left b.left (𝟙 _)
    (by simp) (by simp)) (by simp [prodV])

lemma encode_map (a : U ⟶ X) (b : V ⟶ X) (t : Points (prodV U V)) :
    encode X (Analytification.push (mapV a b) t) =
      (Analytification.push a (Analytification.push (fstV U V) t),
       Analytification.push b (Analytification.push (sndV U V) t)) := by
  have e₁ : mapV a b ≫ fstV X X = fstV U V ≫ a := by
    apply Over.OverMorphism.ext
    simp [mapV,fstV]
  have e₂ : mapV a b ≫ sndV X X = sndV U V ≫ b := by
    apply Over.OverMorphism.ext
    simp [mapV,sndV]
  unfold encode
  rw [← push_comp,← push_comp,e₁,e₂,push_comp,push_comp]

lemma prodGood (hx : good X) (hy : good Y) : good (prodV X Y) := by
  obtain ⟨_,_,_⟩ := hx
  obtain ⟨_,_,_⟩ := hy
  change LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom) ∧
    QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom) ∧ IsSeparated (pullback.fst X.hom Y.hom ≫ X.hom)
  exact ⟨inferInstance,inferInstance,inferInstance⟩

lemma prodDim {r s : ℕ} (hx : IntegralDim X r) (hy : IntegralDim Y s) :
    IntegralDim (prodV X Y) (r+s) := by
  refine ⟨prodGood hx.1 hy.1,?_⟩
  obtain ⟨⟨_,_,_⟩,_,dx⟩ := hx
  obtain ⟨⟨_,_,_⟩,_,dy⟩ := hy
  exact SchemeFoundations.ProperIntersectionTorCycle.integralProductDimension X.hom Y.hom r s dx dy

lemma pairInj (a : U ⟶ X) (b : V ⟶ X) [IsClosedImmersion a.left] [IsClosedImmersion b.left]
    (i : full U ⟶ full X) (j : full V ⟶ full X)
    (hi : ∀ t, i.map t = Analytification.push a t) (hj : ∀ t, j.map t = Analytification.push b t) :
    Function.Injective (back i j).map := by
  intro x y h
  apply Prod.ext
  · apply push_injective a
    rw [← hi,← hi]
    exact congrArg Prod.fst h
  · apply push_injective b
    rw [← hj,← hj]
    exact congrArg Prod.snd h

lemma diagRange [IsSeparated X.hom] (v : X.left) :
    range ((inclusion X v ≫ diagV X).left) = closure {pullback.diagonal X.hom v} := by
  have hr : range (reducedClosureι v) = closure {v} := by
    rw [Scheme.IdealSheafData.range_subschemeι, reducedClosureIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  change range ((pullback.diagonal X.hom) ∘ (reducedClosureι v)) = _
  rw [Set.range_comp,hr]
  refine le_antisymm ?_ (closure_minimal (singleton_subset_iff.mpr
    ⟨v,subset_closure (mem_singleton _),rfl⟩)
    ((pullback.diagonal X.hom).isClosedEmbedding.isClosedMap _ isClosed_closure))
  simpa only [image_singleton] using image_closure_subset_closure_image
    (pullback.diagonal X.hom).continuous (s := {v})

/- Lift the root to the square of the chart and evaluate the transported sections on complex points. -/
lemma chartInfo [IsNoetherian X.left] (hx : good X) (W : X.left.Opens)
    (e : W.toScheme ⟶ affineSpace ℂ n) (he : e ≫ affineSpaceToField ℂ n = W.ι ≫ X.hom)
    (D : (prodV X X).left.Opens) (q : (prodV X X).left)
    (g : (chartSquare e).left ⟶ (prodV X X).left) [IsOpenImmersion g]
    (eg : g = (mapV (Over.homMk W.ι he.symm : chartSpace e ⟶ X)
      (Over.homMk W.ι he.symm : chartSpace e ⟶ X)).left)
    (h : D ≤ g ''ᵁ ⊤) :
    let J : chartSpace e ⟶ X := Over.homMk W.ι he.symm
    let Y := part (prodV X X) D q
    good (chartSpace e) ∧ IsOpenImmersion J.left ∧
    ∃ f g' : Points Y → Points (chartSpace e), Continuous f ∧ Continuous g' ∧
      (∀ y, encode X (Analytification.push (into (prodV X X) D q) y) =
        (Analytification.push J (f y),Analytification.push J (g' y))) ∧
      (∀ y, (fun i => value (X := Y) (sectionOn (P := prodV X X) h q
          ((g.appIso ⊤).inv (sectionDifference e i))) y) =
        coords n (Analytification.push (analyticChart e) (f y)) -
          coords n (Analytification.push (analyticChart e) (g' y))) := by
  intro J Y
  obtain ⟨_,_,_⟩ := hx
  have hJ : IsOpenImmersion J.left := inferInstanceAs (IsOpenImmersion W.ι)
  refine ⟨?_,hJ,?_⟩
  · unfold good
    rw [← Over.w J]
    exact ⟨inferInstance,inferInstance,inferInstance⟩
  let K := into (prodV X X) D q
  have hsub : range K.left ⊆ range g := by
    rintro _ ⟨y,rfl⟩
    rw [← Scheme.Hom.coe_opensRange,← Scheme.Hom.image_top_eq_opensRange]
    exact h y.property
  let a := IsOpenImmersion.lift g K.left hsub
  have ea : a ≫ g = K.left := IsOpenImmersion.lift_fac _ _ _
  have ea' : a ≫ (mapV J J).left = K.left := by rw [← eg]; exact ea
  let l : Y ⟶ chartSquare e := Over.homMk a (by
    change a ≫ (prodV (chartSpace e) (chartSpace e)).hom = Y.hom
    rw [← Over.w (mapV J J),← Category.assoc,ea',Over.w])
  let f := Analytification.push (chartFirst e) ∘ Analytification.push l
  let g' := Analytification.push (chartSecond e) ∘ Analytification.push l
  refine ⟨f,g',(continuousMaps _).comp (continuousMaps _),
    (continuousMaps _).comp (continuousMaps _),?_,?_⟩
  · intro y
    have hK : l ≫ mapV J J = K := Over.OverMorphism.ext ea'
    change encode X (Analytification.push K y) = _
    rw [← hK,push_comp]
    exact encode_map J J _
  · intro y
    funext i
    have hs := restricted (P := prodV X X) h q g rfl l ea (sectionDifference e i)
    rw [← hs,← value_push,difference_value]
    rfl

lemma productInput {r s : ℕ} (a : U ⟶ X) (b : V ⟶ X)
    (i : full U ⟶ full X) (j : full V ⟶ full X)
    (hi : ∀ t, i.map t = Analytification.push a t) (hj : ∀ t, j.map t = Analytification.push b t)
    (M : Model U (full U)) (N : Model V (full V))
    (hm : ∀ t, M.incl t = t) (hn : ∀ t, N.incl t = t)
    (hu : IntegralDim U r) (hv : IntegralDim V s)
    {α β} (ha : Positive M r α) (hb : Positive N s β)
    (C : Cross.{0}) (e : r+s = d+n) :
    IntegralDim (prodV U V) (d+n) ∧
    ∃ P : Model (prodV U V) (locus i j).rightPair, ∃ w,
      Positive P (d+n) w ∧ HEq (cross C _ _ (2*r) (2*s) α β) w ∧
      ∀ t, (back i j).map (P.incl t) = encode X (Analytification.push (mapV a b) t) := by
  rw [← e]
  have sq : IsPullback (fstV U V).left (sndV U V).left U.hom V.hom :=
    IsPullback.of_hasPullback _ _
  obtain ⟨P,hP⟩ := productModelThm _ _ _ _ _ _ _ M N hu.1 hv.1 sq
  obtain ⟨w,hw,he⟩ := productThm _ _ _ _ _ _ _ M N P r s hu hv sq hP C α β ha hb
  refine ⟨prodDim hu hv,P,w,hw,he,?_⟩
  intro t
  rw [hP,hm,hn,encode_map]
  exact Prod.ext (hi _) (hj _)

lemma rootPoint (i : full U ⟶ full X) (j : full V ⟶ full X)
    (P : Model T (locus i j).rightPair) (A : T ⟶ prodV X X)
    (eP : ∀ t, (back i j).map (P.incl t) = encode X (Analytification.push A t))
    (D : (prodV X X).left.Opens) (k : Y ⟶ T) [IsOpenImmersion k.left]
    (hk : ∀ t, A.left t ∈ D → t ∈ range k.left)
    (x : (locus i j).left) (hx : x.val ∉ (locus i j).right)
    (hy : pullback.diagonal X.hom (underlying (i.map x.val.1)) ∈ D) :
    ∃ y, x.val = P.incl (Analytification.push k y) := by
  obtain ⟨t,ht⟩ := (show x.val ∈ range P.incl by rw [P.image]; exact hx)
  have e : Analytification.push A t = Analytification.push (diagV X) (i.map x.val.1) := by
    apply encode_inj
    rw [← eP,ht,encode_diag]
    exact Prod.ext rfl x.property
  have ht' : A.left (underlying t) ∈ D := by
    change underlying (Analytification.push A t) ∈ D
    rw [e]; exact hy
  obtain ⟨y,ey⟩ := (ComplexPoints.mem_range k t).mpr (hk _ ht')
  exact ⟨y,by rw [ey,ht]⟩

/- The neighbourhood in the presentation is the inverse image of D along the diagonal. Every point there admits the local comparison. -/
open private pointDim_closedImmersion from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups

set_option maxHeartbeats 2400000 in
theorem coefficientThm : coefficient := by
  intro X _ _ n hx _ M hM a ha u hu L c hc C r s x y U V d S _ v _ hd T
    H₁ H₂ H₃ h₁ h₂ h₃ α β γ hα hβ hγ i j hi hj h R _ k _ _ N hN b hb eb
    l hl o eo p z W _ e het he f g hg sections m q D hD hz hle hr cuts zero w hw
  have goodX := (modelsThm X hx).1
  have : IsSeparated X.hom := goodX.2.2
  have : IsSeparated p := goodX.2.2
  have hdz : pointDim z = ↑d.toNat :=
    (pointDim_closedImmersion (pullback.diagonal p) v).trans hd.2
  let P := prodV X X
  let A := inclusion X x.val
  let B := inclusion X y.val
  let I := inclusion X v
  let K := mapV A B
  have hA : IsClosedImmersion A.left := inferInstanceAs (IsClosedImmersion (reducedClosureι x.val))
  have hB : IsClosedImmersion B.left := inferInstanceAs (IsClosedImmersion (reducedClosureι y.val))
  have hI : IsClosedImmersion I.left := inferInstanceAs (IsClosedImmersion (reducedClosureι v))
  have hK : IsClosedImmersion K.left := by unfold K mapV; dsimp; rw [pullback_map_eq_pullbackFstFstIso_inv]; infer_instance
  have hI' : IsClosedImmersion (I ≫ diagV X).left :=
    inferInstanceAs (IsClosedImmersion (I.left ≫ pullback.diagonal X.hom))
  have hd' : r.toNat + s.toNat = d.toNat + n := by
    have := hd.1
    unfold d at *
    omega
  obtain ⟨hUV,P₀,ω,hω,eω,hP⟩ := productInput A B i j hi hj H₁ H₂ h₁ h₂
    (support_dim modelsThm hx x) (support_dim modelsThm hx y) hα hβ C hd'
  have hT : IntegralDim T d.toNat :=
    support_dim modelsThm hx (⟨v,hd⟩ : CyclePoint X.left d)
  have : IsIntegral (prodV U V).left := hUV.2.1
  have : IsIntegral T.left := hT.2.1
  have hKr : range K.left = closure {q} := by
    unfold K mapV
    rw [hr]
    exact Scheme.Pullback.range_map U.hom V.hom p p A.left B.left (𝟙 _)
      (by simp [U,A,p]) (by simp [V,B,p])
  obtain ⟨root,hroot,eroot,rroot⟩ := partOpen P (prodV U V) D q K.left (Over.w K) hKr
  obtain ⟨leaf,hleaf,eleaf,_⟩ := partOpen P T D z (I ≫ diagV X).left (Over.w _) (diagRange v)
  let σ := fun i => (g.appIso ⊤).inv (sectionDifference e i)
  let Y := part P D q
  let Z := part P D z
  let τ : Points Y → Fundamental.E n := fun t i =>
    value (X := Y) (sectionOn (P := P) hle q (σ i)) t
  obtain ⟨hY,hZ,inc,_,E,hE,F,G,v₁,v₂,Q,t₀,einc,eG,hτ,hQ,ht₀,hv₁,hv₂,calcEq⟩ :=
    tupleThm P (prodGood goodX goodX) D _ hle hD z q d.toNat n σ m hz hdz cuts zero
  obtain ⟨b₀,hb₀,eq⟩ := calcEq a ha L c hc
  obtain ⟨hW,hJ,f₁,f₂,hf₁,hf₂,hfg,diff⟩ := chartInfo goodX W e he D q g rfl hle
  let J : chartSpace e ⟶ X := Over.homMk W.ι he.symm
  have e₁ : root ≫ K = into P D q := Over.OverMorphism.ext eroot
  have e₂ : leaf ≫ I ≫ diagV X = into P D z := Over.OverMorphism.ext eleaf
  have e₃ : b ≫ k = I := Over.OverMorphism.ext eb
  have hpair (t : Points Y) :
      (back i j).map (P₀.incl (Analytification.push root t)) =
        (Analytification.push J (f₁ t),Analytification.push J (f₂ t)) := by
    rw [hP,← push_comp,e₁]; exact hfg t
  have htrack (t : Points Z) : (l.map (H₃.incl (Analytification.push leaf t))).val =
      P₀.incl (Analytification.push root (Analytification.push inc t)) := by
    apply pairInj A B i j hi hj
    rw [h₃,hl,hP,← push_comp root (mapV A B),e₁,← push_comp inc,einc,← e₂,
      push_comp leaf,push_comp I,encode_diag]
    let t' := Analytification.push b (Analytification.push leaf t)
    have hfst : i.map (N.incl t').val.1 = Analytification.push I (Analytification.push leaf t) := by
      rw [hN]; unfold t'; rw [← push_comp,e₃]
    exact Prod.ext hfst ((N.incl t').property.trans hfst)
  have linj : Function.Injective l.map := by
    intro x y hxy
    rw [hl,hl] at hxy
    exact push_injective b (N.embedding.injective hxy)
  have hw' : HEq w (c _ h (2*n) (2*(d.toNat+n) : ℕ) (pull (back i j) _ u) ω) :=
    hw.trans (capHEq c h _ _ (by omega) eω)
  refine ⟨k.left ⁻¹ᵁ (pullback.diagonal p ⁻¹ᵁ D),?_,?_⟩
  · change pullback.diagonal p (k.left o) ∈ D
    rw [eo]; exact hz
  intro t ht
  have mem : pullback.diagonal p (underlying (i.map (N.incl t).val.1)) ∈ D := by
    rw [hN]; exact ht
  obtain ⟨y₀,ey₀⟩ := rootPoint i j P₀ K hP D root rroot (N.incl t) (outside N t) mem
  have result := compareAt h hE hc P₀ F G H₃ root hroot inc leaf hleaf l linj eG htrack
    hUV hY hT hZ hω hv₁ hγ hv₂ τ hτ Q t₀ hQ ht₀ (a n) b₀ (m : ℚ) hb₀ eq
    J (analyticChart e) hJ (chart_etale e) hW M hM u hu (back i j) (fun _ => Iff.rfl)
    f₁ f₂ hf₁ hf₂ hpair diff (N.incl t) (outside N t) y₀ ey₀
  have res := readHEq (point (Cap.out (locus i j)) _ (outside N t)) (by omega) hw' result
  rw [map_smul,Int.cast_smul_eq_zsmul] at res
  exact res

end GeoVolumeTwo.Betti.DiagonalGerm
