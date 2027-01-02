import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomSectionChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary

noncomputable section
open CategoryTheory CategoryTheory.Limits Topology JointGeometry.Spectra.Specs
open P202Specs.RelativeSingularChains IndexGeometry.TOP05 P202Specs.GoodPairQuotient
open HomologicalComplex Set
open scoped unitInterval
namespace IndexGeometry.TOP08.ThomSectionChains
open ThomFamily
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {A B D X Y Z : TopCat.{u}} (p : C(A,X))

lemma coneCases {P : (fibreCone p).total → Prop}
    (l : ∀ x, P (centre p x)) (r : ∀ x, P ((fibreCone p).sec x))
    (v : ∀ t a, P (radius p (t,a))) : ∀ z, P z := by
  intro z
  induction z using Quot.ind with
  | _ w =>
    rcases w with (x|x)|⟨t,a⟩
    · exact l x
    · exact r x
    · exact v t a

theorem functorial : Expected.functorial.{u} := by
  constructor
  · intro A X p
    have e : pairMap (identity p) = 𝟙 _ := by
      apply PairMap.ext
      ext z
      exact coneCases p (P := fun w => (pairMap (identity p)).map w = w)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) z
    refine ⟨e,?_⟩
    unfold map
    rw [e]
    exact (relativeFunctor OrdinarySpec.sing).map_id _
  · intro A B D X Y Z p q r s t
    have e : pairMap (t.comp s) = pairMap s ≫ pairMap t := by
      apply PairMap.ext
      ext z
      induction z using coneCases p <;> rfl
    refine ⟨e,?_⟩
    unfold map
    rw [e]
    exact (relativeFunctor OrdinarySpec.sing).map_comp _ _

theorem naturality : Expected.naturality.{u} := by
  intro A B X Y p q s
  let b : pointed p ⟶ pointed q :=
    ⟨TopCat.ofHom s.map.hom, by rintro _ rfl; exact s.map.point_eq⟩
  have e : pairMap s ≫ collapsePair q = collapsePair p ≫ b := by
    apply PairMap.ext
    ext z
    induction z using coneCases p <;> rfl
  let F := relativeFunctor OrdinarySpec.sing
  change F.map (pairMap s) ≫ F.map (collapsePair q) = F.map (collapsePair p) ≫ F.map b
  rw [← F.map_comp,e,F.map_comp]

theorem coherence : Expected.coherence.{u} := by
  intro A X Y Z p i j g h
  have e : (comparison p j).comp (overMap p i j g h) = comparison p i := by
    have he : j.comp g = i := ContinuousMap.ext h
    unfold Square.comp
    simp only [comparison,overMap,he]
    rfl
  have k := functorial.2 (overMap p i j g h) (comparison p j)
  rw [e] at k
  exact ⟨k.1.symm,k.2.symm⟩

theorem composite : Expected.composite.{u} := by
  intro A X Y Z p i j
  have e : (nest p i j).comp (flatten p i j) = identity _ := by
    have he : ((nest p i j).comp (flatten p i j)).total =
        (identity (pull (pull p i) j)).total := by
      apply ContinuousMap.ext
      rintro ⟨⟨z,⟨⟨y,a⟩,ha⟩⟩,hz⟩
      change j z = y at hz
      subst y
      rfl
    exact (show ∀ s t : Square (pull (pull p i) j) (pull (pull p i) j),
      s.total = t.total → s.base = t.base → s = t by
        rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl; rfl) _ _ he rfl
  refine ⟨rfl,e,rfl,?_⟩
  rw [← (functorial.2 _ _).2,← (functorial.2 _ _).2]
  rfl

def height : C((fibreCone p).total,I) :=
  ⟨Quot.lift (Sum.elim (Sum.elim (fun _ => (0 : I)) (fun _ => 1)) Prod.fst) (by
    intro _ _ h; cases h <;> rfl),continuous_quot_lift _ (continuous_sumElim.mpr
      ⟨continuous_sumElim.mpr ⟨continuous_const,continuous_const⟩,continuous_fst⟩)⟩

lemma sectionHeight (z : (fibreCone p).total) :
    z ∈ (pair p).subspace ↔ height p z = 1 := by
  constructor
  · rintro ⟨x,rfl⟩; rfl
  induction z using coneCases p with
  | l x => intro h; exact absurd h (show (0 : I) ≠ 1 from zero_ne_one)
  | r x => exact fun _ => ⟨x,rfl⟩
  | v t a =>
    intro h
    change t = 1 at h
    subst t
    exact ⟨p a,(Quot.sound (FibreConeRel.top (p := p) a)).symm⟩

def stretch (s t : I) : I :=
  ⟨min 1 ((1 + (s : ℝ)) * t),le_min zero_le_one
    (mul_nonneg (add_nonneg zero_le_one s.property.1) t.property.1),min_le_left _ _⟩

lemma stretchOne (s : I) : stretch s 1 = 1 := by
  apply Subtype.ext
  change min (1 : ℝ) ((1 + (s : ℝ)) * 1) = 1
  rw [mul_one,min_eq_left (le_add_of_nonneg_right s.property.1)]

def move (s : I) : C((fibreCone p).total,(fibreCone p).total) :=
  descend p (centre p) (fibreCone p).sec
    ⟨fun z => radius p (stretch s z.1,z.2),(radius p).continuous.comp
      ((Continuous.subtype_mk (by fun_prop : Continuous (fun z : I × A =>
        min (1 : ℝ) ((1 + (s : ℝ)) * z.1.val))) _).prodMk continuous_snd)⟩
    (fun a => by
      have h : stretch s 0 = 0 := Subtype.ext (by simp [stretch])
      change radius p (stretch s 0,a) = _
      rw [h]; exact Quot.sound (.bottom a))
    (fun a => by
      change radius p (stretch s 1,a) = _
      rw [stretchOne]; exact Quot.sound (.top a))

lemma moveCont : Continuous (fun z : I × (fibreCone p).total => move p z.1 z.2) := by
  have h : IsQuotientMap (Quot.mk (FibreConeRel p)) := isQuotientMap_quot_mk
  apply h.continuous_lift_prod_right
  let a : C(I × (X ⊕ X),(fibreCone p).total) :=
    ⟨fun z => Quot.mk _ (.inl z.2),continuous_quot_mk.comp (continuous_inl.comp continuous_snd)⟩
  let b : C(I × (I × A),(fibreCone p).total) :=
    ⟨fun z => radius p (stretch z.1 z.2.1,z.2.2),(radius p).continuous.comp
      ((Continuous.subtype_mk (by fun_prop : Continuous (fun z : I × (I × A) =>
        min (1 : ℝ) ((1 + z.1.val) * z.2.1.val))) _).prodMk continuous_snd.snd)⟩
  exact ((continuous_sumElim.mpr ⟨a.continuous,b.continuous⟩).comp
    Homeomorph.prodSumDistrib.continuous).congr (by rintro ⟨s,(x|x)|w⟩ <;> rfl)

lemma good (x : X) : ∃ D : Data.{u}, D.pair = pair p := by
  let V : Set (pair p).space := {z | 1/2 < (height p z : ℝ)}
  have hc : IsClosed (pair p).subspace := by
    rw [show (pair p).subspace = height p ⁻¹' {1} from Set.ext (sectionHeight p)]
    exact isClosed_singleton.preimage (height p).continuous
  have ho : IsOpen V := isOpen_lt continuous_const (height p).continuous.subtype_val
  have hs : (pair p).subspace ⊆ V := by
    rintro _ ⟨y,rfl⟩
    change (1 : ℝ)/2 < 1
    norm_num
  have hm (s : I) (z : (fibreCone p).total) : z ∈ V → move p s z ∈ V := by
    induction z using coneCases p with
    | l | r => exact id
    | v t a =>
      change 1/2 < (t : ℝ) → 1/2 < min (1 : ℝ) ((1 + (s : ℝ)) * t)
      intro h
      exact lt_min (by norm_num) (h.trans_le (le_mul_of_one_le_left t.property.1
        (le_add_of_nonneg_right s.property.1)))
  let F : C(I × V,V) :=
    ⟨fun z => ⟨move p z.1 z.2.val,hm _ _ z.2.property⟩,
      ((moveCont p).comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  refine ⟨⟨pair p,⟨_,x,rfl⟩,hc,V,ho,hs,F,?_,?_,?_⟩,rfl⟩
  · rintro ⟨z,hz⟩
    apply Subtype.ext
    change move p 0 z = z
    clear hz
    induction z using coneCases p with
    | l | r => rfl
    | v t a =>
      have e : stretch 0 t = t := Subtype.ext (by simp [stretch,min_eq_right t.property.2])
      exact congrArg (fun u => radius p (u,a)) e
  · rintro ⟨z,hz⟩
    change move p 1 z ∈ (pair p).subspace
    induction z using coneCases p with
    | l y => change (1 : ℝ)/2 < 0 at hz; norm_num at hz
    | r y => exact ⟨y,rfl⟩
    | v t a =>
      change 1/2 < (t : ℝ) at hz
      apply (sectionHeight p _).mpr
      apply Subtype.ext
      change min (1 : ℝ) ((1 + 1) * t.val) = 1
      exact min_eq_left (by linarith)
  · rintro s ⟨z,hz⟩ h
    apply Subtype.ext
    change move p s z = z
    change z ∈ (pair p).subspace at h
    obtain ⟨y,rfl⟩ := h
    rfl

open P202Specs.SingularChains OrdinarySpec

lemma quotientQuasi (D : Data.{u}) :
    QuasiIso (relativeMap sing (quotientPairMap D.pair)) := by
  let f := quotientPairMap D.pair
  have : QuasiIso (relativeMap (chainFunctor ℤ ℤ) f) := by
    rw [quasiIso_iff]
    intro n
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
    exact P202.GoodPairQuotient.relative_quotient_isIso_conditional
      P202.Excision.isomorphism P202.Excision.naturality ℤ D n
  apply (quasiIso_iff_comp_left
    (P202.CohomologyExcisionMV.relativeExtensionIso ℤ D.pair).hom
    (relativeMap sing f)).mp
  rw [P202.CohomologyExcisionMV.relativeExtensionIso_natural]
  infer_instance

lemma quotientFactor (x : X) (hc : ThomFamilySpec.quotientCone.{u}) :
    ∃ e : quotientPair (pair p) ≅ pointed p,
      quotientPairMap (pair p) ≫ e.hom = collapsePair p := by
  obtain ⟨e,ep,el,ev⟩ := hc p
  let D := fibreCone p
  let P := pair p
  let Q := quotientPair P
  let q := quotientProjection P
  have es (y : X) : D.collapse (D.sec y) = D.reduced.point :=
    Quot.sound (.sectionPt y)
  have eq (y : X) : q (D.sec y) = q (D.sec x) :=
    (P202.GoodPairQuotient.quotient_eq_iff P _ _).mpr
      (.inr ⟨⟨y,rfl⟩,⟨x,rfl⟩⟩)
  let a : Q ⟶ pointed p := by
    have h : ∀ z w, (collapseSetoid P).r z w → D.collapse z = D.collapse w := by
      rintro z w (rfl|⟨⟨y,rfl⟩,⟨y',rfl⟩⟩)
      · rfl
      exact (es y).trans (es y').symm
    let c : C(Q.space,D.reduced) := ⟨Quotient.lift D.collapse h,
      (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).continuous_iff.mpr
        D.collapse.continuous⟩
    refine ⟨TopCat.ofHom (ContinuousMap.comp ⟨e,e.continuous⟩ c),?_⟩
    rintro _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact (congrArg e (es y)).trans ep
  let raw : C(D.total ⊕ (PUnit : Type u),Q.space) :=
    ⟨Sum.elim q (fun _ => q (D.sec x)),
      continuous_sumElim.mpr ⟨q.hom.continuous,continuous_const⟩⟩
  let b : C(D.reduced,Q.space) :=
    ⟨Quot.lift raw (by intro _ _ h; cases h with | sectionPt y => exact eq y),
      continuous_quot_lift _ raw.continuous⟩
  let d : pointed p ⟶ Q := by
    refine ⟨TopCat.ofHom (b.comp ⟨e.symm,e.symm.continuous⟩),?_⟩
    rintro _ (rfl : _ = (space p).point)
    change b (e.symm (space p).point) ∈ Q.subspace
    rw [← ep,e.symm_apply_apply]
    exact ⟨_,⟨x,rfl⟩,rfl⟩
  refine ⟨⟨a,d,?_,?_⟩,?_⟩
  · apply PairMap.ext
    ext z
    obtain ⟨w,rfl⟩ := (P202.GoodPairQuotient.quotientProjection_isQuotientMap P).surjective z
    change b (e.symm (e (D.collapse w))) = q w
    rw [e.symm_apply_apply]
    rfl
  · apply PairMap.ext
    ext z
    obtain ⟨w,rfl⟩ := e.surjective z
    change a.map (b (e.symm (e w))) = e w
    rw [e.symm_apply_apply]
    induction w using Quot.ind with
    | _ w =>
      rcases w with w|⟨⟩
      · rfl
      · exact congrArg e (es x)
  · apply PairMap.ext
    ext z
    change e (D.collapse z) = (collapsePair p).map z
    induction z using coneCases p with
    | l y => exact el y
    | r y => exact (congrArg e (es y)).trans ep
    | v t a => exact ev t a

lemma fullZero (P : Pair.{u}) (h : ∀ z, z ∈ P.subspace) :
    IsZero (Chains.integralChains P) := by
  have : IsIso P.inclusion :=
    ⟨⟨TopCat.ofHom ⟨fun z => ⟨z,h z⟩,continuous_id.subtype_mk _⟩,rfl,rfl⟩⟩
  exact isZero_cokernel_of_epi (sing.map P.inclusion)

theorem collapseIso : Expected.collapseIso.{u} := by
  intro hc A X p
  cases isEmpty_or_nonempty X with
  | inl h =>
    obtain ⟨e,ep,_,_⟩ := hc p
    have a := fullZero (pair p) (fun z => isEmptyElim ((fibreCone p).proj z))
    have b := fullZero (pointed p) (by
      intro z
      obtain ⟨w,rfl⟩ := e.surjective z
      induction w using Quot.ind with
      | _ w =>
        rcases w with w|⟨⟩
        · exact isEmptyElim ((fibreCone p).proj w)
        · exact ep)
    have : IsIso (collapse p) :=
      isIso_of_source_target_iso_zero _ a.isoZero b.isoZero
    infer_instance
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨D,hD⟩ := good p x
    have hq := quotientQuasi D
    rw [hD] at hq
    obtain ⟨e,he⟩ := quotientFactor p x hc
    let F := relativeFunctor sing
    change QuasiIso (F.map (collapsePair p))
    rw [← he,F.map_comp]
    have : QuasiIso (F.map (quotientPairMap (pair p))) := hq
    infer_instance

variable (i : C(Y,X))

lemma pullOpen (hi : IsOpenEmbedding i) : IsOpenEmbedding (comparison p i).total := by
  have emb : IsEmbedding (comparison p i).total := by
    apply IsEmbedding.of_comp (comparison p i).total.continuous
      (p.continuous.prodMk continuous_id)
    have e : (fun a => (p a,id a)) ∘ (comparison p i).total =
        Prod.map i id ∘ (Subtype.val : pullTotal p i → Y × A) := by
      funext z
      exact Prod.ext z.property.symm rfl
    rw [e]
    exact (hi.isEmbedding.prodMap .id).comp .subtypeVal
  refine ⟨emb,?_⟩
  have e : range (comparison p i).total = p ⁻¹' range i := by
    ext a
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,z.property⟩
    · rintro ⟨y,h⟩
      exact ⟨⟨(y,a),h⟩,rfl⟩
  rw [e]
  exact hi.isOpen_range.preimage p.continuous

abbrev Raw {B Z : TopCat.{u}} (_ : C(B,Z)) := (Z ⊕ Z) ⊕ (I × B)

def rawMap : Raw (pull p i) → Raw p :=
  Sum.map (Sum.map i i) (Prod.map id (comparison p i).total)

lemma rawComm (w : Raw (pull p i)) :
    (pairMap (comparison p i)).map (Quot.mk _ w) = Quot.mk _ (rawMap p i w) := by
  rcases w with (x|x)|⟨t,a⟩ <;> rfl

lemma rawRange (w : Raw p) :
    w ∈ range (rawMap p i) ↔ (fibreCone p).proj (Quot.mk _ w) ∈ range i := by
  constructor
  · rintro ⟨(y|y)|⟨t,a⟩,rfl⟩
    · exact ⟨y,rfl⟩
    · exact ⟨y,rfl⟩
    · exact ⟨_,a.property⟩
  · rintro ⟨y,h⟩
    rcases w with (x|x)|⟨t,a⟩
    · exact ⟨.inl (.inl y),congrArg (fun x : X => Sum.inl (Sum.inl x)) h⟩
    · exact ⟨.inl (.inr y),congrArg (fun x : X => Sum.inl (Sum.inr x)) h⟩
    · exact ⟨.inr (t,⟨(y,a),h⟩),rfl⟩

lemma rawLift {w z : Raw p} (h : FibreConeRel p w z)
    (mem : (fibreCone p).proj (Quot.mk _ w) ∈ range i) :
    ∃ a b, rawMap p i a = w ∧ rawMap p i b = z ∧ FibreConeRel (pull p i) a b := by
  obtain ⟨y,hy⟩ := mem
  cases h with
  | bottom a =>
    let b : pullTotal p i := ⟨(y,a),hy⟩
    exact ⟨.inr (0,b),.inl (.inl y),rfl,congrArg (fun x : X => Sum.inl (Sum.inl x)) hy,.bottom b⟩
  | top a =>
    let b : pullTotal p i := ⟨(y,a),hy⟩
    exact ⟨.inr (1,b),.inl (.inr y),rfl,congrArg (fun x : X => Sum.inl (Sum.inr x)) hy,.top b⟩

/-- The raw image of a saturated subset is saturated. This only uses lifting
of the two endpoint relations, and needs no quotient base change theorem. -/
lemma extendSet (hi : IsOpenEmbedding i) (S : Set (pair (pull p i)).space) :
    ∃ T : Set (pair p).space,
      (∀ z, (pairMap (comparison p i)).map z ∈ T ↔ z ∈ S) ∧
      T = (pairMap (comparison p i)).map '' S ∧ (IsOpen S → IsOpen T) := by
  let q := Quot.mk (FibreConeRel (pull p i))
  let W := rawMap p i '' (q ⁻¹' S)
  have inj : Function.Injective (rawMap p i) :=
    (hi.injective.sumMap hi.injective).sumMap
      (Function.injective_id.prodMap (pullOpen p i hi).injective)
  have hw (a) : rawMap p i a ∈ W ↔ q a ∈ S := by
    constructor
    · rintro ⟨b,hb,h⟩
      exact inj h ▸ (show q b ∈ S from hb)
    · exact fun h => ⟨a,h,rfl⟩
  have sat : ∀ w z, FibreConeRel p w z → W w = W z := by
    intro w z h
    by_cases m : (fibreCone p).proj (Quot.mk _ w) ∈ range i
    · obtain ⟨a,b,rfl,rfl,hab⟩ := rawLift p i h m
      apply propext
      change rawMap p i a ∈ W ↔ rawMap p i b ∈ W
      rw [hw,hw,show q a = q b from Quot.sound hab]
    · have n : (fibreCone p).proj (Quot.mk _ z) ∉ range i := by
        rw [← Quot.sound h]; exact m
      exact propext ⟨fun hw => (m ((rawRange p i w).mp (image_subset_range _ _ hw))).elim,
        fun hz => (n ((rawRange p i z).mp (image_subset_range _ _ hz))).elim⟩
  let T : Set (pair p).space := Quot.lift W sat
  have ht : ∀ z, (pairMap (comparison p i)).map z ∈ T ↔ z ∈ S := by
    intro z
    induction z using Quot.ind with
    | _ w => rw [rawComm]; exact hw w
  refine ⟨T,ht,Subset.antisymm ?_ (image_subset_iff.mpr fun z hz => (ht z).mpr hz),?_⟩
  · intro z
    induction z using Quot.ind with
    | _ w =>
      intro h
      change w ∈ W at h
      obtain ⟨a,ha,rfl⟩ := h
      exact ⟨q a,ha,rawComm p i a⟩
  · intro h
    have hq : IsQuotientMap (Quot.mk (FibreConeRel p)) := isQuotientMap_quot_mk
    apply hq.isOpen_preimage.mp
    have ho : IsOpenMap (rawMap p i) :=
      (hi.isOpenMap.sumMap hi.isOpenMap).sumMap
        (IsOpenMap.id.prodMap (pullOpen p i hi).isOpenMap)
    exact ho _ (h.preimage (show Continuous q from continuous_quot_mk))

theorem openRestriction : Expected.openRestriction.{u} := by
  intro A X Y p i hi
  let f := (pairMap (comparison p i)).map
  have inj : Function.Injective f := by
    intro x y h
    obtain ⟨T,hT,_⟩ := extendSet p i hi {y}
    exact (hT x).mp (show f x ∈ T by rw [h]; exact (hT y).mpr rfl)
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap f.hom.continuous inj ?_,?_,?_⟩
  · intro S hS
    obtain ⟨T,_,e,h⟩ := extendSet p i hi S
    rw [← e]
    exact h hS
  · ext z
    induction z using Quot.ind with
    | _ w =>
      constructor
      · rintro ⟨a,ha⟩
        change (fibreCone p).proj (Quot.mk _ w) ∈ range i
        rw [← ha]
        induction a using Quot.ind with
        | _ b =>
          rw [rawComm]
          exact (rawRange p i _).mp ⟨b,rfl⟩
      · intro h
        obtain ⟨b,rfl⟩ := (rawRange p i w).mpr h
        exact ⟨_,rawComm p i b⟩
  · ext z
    change f z ∈ (pair p).subspace ↔ z ∈ (pair (pull p i)).subspace
    rw [sectionHeight,sectionHeight]
    induction z using coneCases (pull p i) <;> rfl

theorem intersections : Expected.intersections.{u} := by
  intro A X p U V hu hv
  let inc := fun W : Set X => (⟨Subtype.val,continuous_subtype_val⟩ : C(TopCat.of W,X))
  have e (W : Set X) (h : IsOpen W) :
      range (pairMap (comparison p (inc W))).map = (fibreCone p).proj ⁻¹' W := by
    rw [(openRestriction p (inc W) h.isOpenEmbedding_subtypeVal).2.1]
    exact congrArg (fun s => (fibreCone p).proj ⁻¹' s) Subtype.range_val
  change range (pairMap (comparison p (inc (U ∩ V)))).map =
    range (pairMap (comparison p (inc U))).map ∩ range (pairMap (comparison p (inc V))).map
  rw [e _ (hu.inter hv),e _ hu,e _ hv,preimage_inter]

end IndexGeometry.TOP08.ThomSectionChains
