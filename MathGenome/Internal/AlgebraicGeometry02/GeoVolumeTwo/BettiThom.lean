import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiThom
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiCap
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiDual
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Topology
open scoped TensorProduct
open P202Specs P202Specs.RelativeSingularChains P202Specs.SingularChains
open P202Specs.LocalOrientation P202Specs.RelativeCupProduct P202Specs.CohomologyPairs
open GeoVolumeTwo.Analytification
namespace GeoVolumeTwo.Betti.Thom
open Fundamental GeoVolumeTwo.Betti.Dual

variable {P Q : Pair.{0}} {p q : ℕ}

lemma natural_eval (f : P ⟶ Q) (p : ℕ) (a : HC Q p) (x : H P p) :
    ev P p (pull f p a) x = ev Q p a (Betti.push f p x) :=
  P202.UniversalCoefficientsCohomology.evaluation_natural ℚ ℚ ℚ
    (relativeMap (ordinaryFunctor ℚ ℚ) f) LinearMap.id p a x

lemma unique_dual {x : H P p} (hx : IsGenerator ℚ x) :
    ∃! a : HC P p, ev P p a x = 1 := by
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ _ x) hx
  obtain ⟨a,ha⟩ := (Duality.evaluate P p).surjective e.symm.toLinearMap
  have h : ev P p a x = 1 := by
    change Duality.evaluate P p a x = 1
    rw [ha]
    exact e.symm_apply_eq.mpr (one_smul ℚ x).symm
  refine ⟨a,h,?_⟩
  intro b hb
  apply (Duality.evaluate P p).injective
  apply LinearMap.ext
  intro z
  obtain ⟨r,rfl⟩ := hx.surjective z
  change ev P p b (r • x) = ev P p a (r • x)
  rw [map_smul,map_smul,h,hb]

lemma eval_cross (C : RelativeCup.{0}) (K : Cross.{0}) (h : Excisive (box P Q))
    (a : HC P p) (b : HC Q q) (x : H P p) (y : H Q q) :
    ev (box P Q).unionPair (p+q)
      (C.cup _ h p q (pull (first P Q) p a) (pull (second P Q) q b))
      (cross K P Q p q x y) = ev P p a x * ev Q q b y := by
  let L := TensorProduct.lift ((ev P p a).smulRight (ev Q q b))
  have ht := Relative.test_coordinates C h a b L (fun _ _ => rfl)
  obtain ⟨c,hc⟩ := Shuffles.exists_rep P p x
  obtain ⟨d,hd⟩ := Shuffles.exists_rep Q q y
  have he := (Relative.cls_rep (K.shuffle P Q p q c d x y hc hd)).symm.trans
    (Relative.cls_rep (Relative.unionCross_rep hc hd))
  unfold cross
  rw [he]
  have e := LinearMap.congr_fun ht (DirectSum.lof ℚ _ _
    (⟨(p,q),rfl⟩ : AlexanderWhitney.Diagonal (p+q)) (x ⊗ₜ[ℚ] y))
  simp only [LinearMap.comp_apply, DirectSum.component.of] at e
  exact e.symm

lemma reindex_eval {m : ℕ} (h : p = m) (a : HC P p) (x : H P p) :
    ev P m (h ▸ a) (h ▸ x) = ev P p a x := by subst m; rfl

open SimplexLocal ProductOrientation ComplexOrientation

def joinLast (n : ℕ) : (box (origin n) (origin 1)).unionPair ⟶ origin (n+1) :=
  ⟨TopCat.ofHom ⟨Fin.appendHomeomorph n 1,(Fin.appendHomeomorph n 1).continuous⟩, by
    intro x hx h
    have he : Fin.append (0 : E n) (0 : E 1) = 0 := by
      funext i
      cases i using Fin.addCases <;> simp
    have e : (x : E n × E 1) = ((0 : E n),(0 : E 1)) :=
      (Fin.appendHomeomorph n 1).injective (h.trans he.symm)
    exact hx.elim (fun a => a (congrArg Prod.fst e)) (fun a => a (congrArg Prod.snd e))⟩

lemma join_split (n : ℕ) : joinLast n ≫ splitLast n = 𝟙 _ := by
  apply PairMap.ext
  apply TopCat.hom_ext
  exact ContinuousMap.ext (Fin.appendHomeomorph (X := ℂ) n 1).symm_apply_apply

lemma join_rep (K : Cross.{0}) (n : ℕ) (h : 2*n+2 = 2*(n+1)) :
    Represents (origin (n+1)) (2*(n+1)) (Finsupp.single (positiveSimplex (n+1) 0) 1)
      (h ▸ Betti.push (joinLast n) (2*n+2 : ℕ) (cross K (origin n) (origin 1) (2*n) 2
        (standardClass n 0) (standardClass 1 0))) := by
  have aux : ∀ (a : E (n+1)) (f : (box (origin n) (origin 1)).unionPair ⟶ localPair _ a),
      Fin.append (0 : E n) (0 : E 1) = a →
      (∀ x, f.map x = Fin.append x.1 x.2) →
      Represents (localPair _ a) (2*(n+1)) (Finsupp.single (positiveSimplex (n+1) a) 1)
        (h ▸ Betti.push f (2*n+2 : ℕ) (cross K (origin n) (origin 1) (2*n) 2
          (standardClass n 0) (standardClass 1 0))) := by
    rintro _ f rfl hf
    have ef : f = ComplexShuffle.concat (0 : E n) (0 : E 1) :=
      PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext hf))
    subst f
    exact ComplexShuffle.productThm K n 1 0 0 _ _ _ (centered _) (centered _)
      (centered _) _ _ (standard_rep n 0) (standard_rep 1 0)
  apply aux 0 (joinLast n) _ (fun _ => rfl)
  funext i
  cases i using Fin.addCases <;> simp

lemma eval_split (n : ℕ) (a : HC (box (origin n) (origin 1)).unionPair (2*n+2))
    (x : H (box (origin n) (origin 1)).unionPair (2*n+2 : ℕ)) :
    ev _ _ (pull (splitLast n) (2*n+2) a) (Betti.push (joinLast n) (2*n+2 : ℕ) x) =
      ev _ _ a x := by
  rw [natural_eval,push_comp_apply,join_split]
  unfold Betti.push
  rw [CategoryTheory.Functor.map_id]
  rfl

lemma castHC {m : ℕ} (h : p = m) (a : HC P p) : HEq (h ▸ a : HC P m) a := by subst m; rfl

theorem normalProductThm : normalProduct := by
  choose a ha hu using fun n => (show ∃ a : HC (origin n) (2*n), ev _ _ a (standardClass n 0) = 1 ∧ ∀ b, ev _ _ b (standardClass n 0) = 1 → b = a from unique_dual (P := origin n) (p := 2*n)
    (standard_generator n 0))
  refine ⟨a,fun n => ⟨_,standard_rep n 0,ha n⟩,?_⟩
  intro C n
  have ho (m : ℕ) : IsOpen (origin m).subspace :=
    isOpen_ne_fun continuous_id continuous_const
  have h := openComparisonThm (box (origin n) (origin 1))
    ⟨(ho n).preimage continuous_fst,(ho 1).preimage continuous_snd⟩
  refine ⟨h,?_⟩
  obtain ⟨K⟩ := relativeKunnethThm.{0}.1
  let b := C.cup _ h (2*n) 2 (pull (first (origin n) (origin 1)) _ (a n))
    (pull (second (origin n) (origin 1)) 2 (a 1))
  have e : 2*n+2 = 2*(n+1) := by omega
  let c := pull (splitLast n) (2*n+2) b
  have hc : (e ▸ c : HC (origin (n+1)) (2*(n+1))) = a (n+1) := by
    apply hu
    have rep := Relative.cls_rep (join_rep K n e)
    rw [show standardClass (n+1) 0 = _ from rep]
    refine (reindex_eval (P := origin (n+1)) e c _).trans ?_
    refine (eval_split n b _).trans ?_
    refine (eval_cross C K h (a n) (a 1) _ _).trans ?_
    exact (congrArg₂ (· * ·) (ha n) (ha 1)).trans (one_mul _)
  exact (heq_of_eq hc.symm).trans (castHC e c)

open P202Specs.MayerVietoris P202.ThomClass CategoryTheory.Limits
section Gluing
variable {T : Type} [TopologicalSpace T] {d : ℕ}
abbrev overBase (U : Set T) := piece (diag T) (Prod.fst ⁻¹' U)

def overSlice {U : Set T} (x : T) (hx : x ∈ U) : localPair T x ⟶ overBase U :=
  ⟨TopCat.ofHom ⟨fun y => ⟨(x,y),hx⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩,
    fun _ h => h⟩

def overMono {U V : Set T} (h : U ⊆ V) : overBase U ⟶ overBase V :=
  pieceMono (diag T) (Set.preimage_mono h : Prod.fst ⁻¹' U ⊆ Prod.fst ⁻¹' V)

lemma pull_trans {B : Pair.{0}} (f : P ⟶ Q) (g : Q ⟶ B) (a : HC B p) :
    pull f p (pull g p a) = pull (f ≫ g) p a := by
  unfold pull relativePullback
  rw [op_comp,Functor.map_comp]
  rfl

variable (z : ∀ x : T, H (localPair T x) d)
def Matches (U : Set T) (a : HC (overBase U) d) :=
  ∀ (x : T) (hx : x ∈ U),
    ev _ d (pull (overSlice x hx) d a) (z x) = 1

lemma matches_mono {U V : Set T} (h : U ⊆ V) {a : HC (overBase V) d}
    (ha : Matches z V a) : Matches z U (pull (overMono h) d a) := by
  intro x hx
  rw [pull_trans]
  exact ha x (h hx)

def LocalSection (U : Set T) :=
  ∀ V : Set T, IsOpen V → V ⊆ U → IsZero (relativeCohomology ℚ ℚ (overBase V) ((d : ℤ)-1)) ∧ ∃! a, Matches z V a

lemma extend_section {U V : Set T} (hu : IsOpen U) (hv : IsOpen V)
    (hs : LocalSection z U) (hv' : ∃ b, Matches z V b) :
    ∃ c, Matches z (U ∪ V) c := by
  obtain ⟨a,ha,_⟩ := (hs U hu Set.Subset.rfl).2
  obtain ⟨b,hb⟩ := hv'
  have hi := hs (U ∩ V) (hu.inter hv) Set.inter_subset_left
  have hab : pull (overMono (Set.inter_subset_left : U ∩ V ⊆ U)) d a =
      pull (overMono (Set.inter_subset_right : U ∩ V ⊆ V)) d b :=
    hi.2.unique (matches_mono z _ ha) (matches_mono z _ hb)
  obtain ⟨c,hc,_⟩ := relative_openUnion_glue_unique ℚ ℚ (diag T) (hu.preimage continuous_fst)
    (hv.preimage continuous_fst) d hi.1 a b hab
  change pull (overMono (Set.subset_union_left : U ⊆ U ∪ V)) d c = a ∧
    pull (overMono (Set.subset_union_right : V ⊆ U ∪ V)) d c = b at hc
  refine ⟨c,?_⟩
  rintro x (hx|hx)
  · have e := ha x hx
    rw [← hc.1,pull_trans] at e
    exact e
  · have e := hb x hx
    rw [← hc.2,pull_trans] at e
    exact e

lemma global_section [CompactSpace T]
    (h : ∀ x : T, ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ LocalSection z U) :
    ∃ a : HC (diag T) d, ∀ x, ev _ d (pull (slice x) d a) (z x) = 1 := by
  classical
  choose U ho hx hs using h
  obtain ⟨s,hc⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  have aux (t : Finset T) : ∃ a, Matches z (⋃ x ∈ t, U x) a := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨0,fun x hx => ?_⟩
      simp at hx
    | @insert x t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact extend_section z (ho x) (isOpen_biUnion (fun y _ => ho y)) (hs x) ih
  obtain ⟨a,ha⟩ := aux s
  let f : diag T ⟶ overBase (⋃ x ∈ s, U x) :=
    ⟨TopCat.ofHom ⟨fun t => ⟨t,hc (Set.mem_univ t.1)⟩,continuous_id.subtype_mk _⟩,
      fun _ h => h⟩
  refine ⟨pull f d a, fun x => ?_⟩
  rw [pull_trans]
  exact ha x (hc trivial)
end Gluing

section Charts
open P202Specs.ThomClass
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {n d : ℕ}

lemma excise (f : P ⟶ Q) (ho : IsOpen Q.subspace) (hf : IsOpenEmbedding f.map)
    (hr : ∀ x, x ∈ P.subspace ↔ f.map x ∈ Q.subspace)
    (hs : Q.subspaceᶜ ⊆ Set.range f.map) (j : ℤ) :
    IsIso ((relativeCohomologyFunctor ℚ ℚ j).map f.op) := by
  let e := pairIsoOfHomeomorph P (openPair Q (Set.range f.map))
    hf.toIsEmbedding.toHomeomorph hr
  let i := openPairInclusion Q (Set.range f.map)
  let F := relativeCohomologyFunctor ℚ ℚ j
  have : IsIso (F.map i.op) := openPairInclusion_isIso Q ho _ hf.isOpen_range hs ℚ j
  have he : f = e.hom ≫ i := PairMap.ext _ _ rfl
  change IsIso (F.map f.op)
  rw [he,op_comp,F.map_comp]
  infer_instance

lemma bij_pull (f : P ⟶ Q) (d : ℕ)
    (h : IsIso ((relativeCohomologyFunctor ℚ ℚ d).map f.op)) :
    Function.Bijective (pull f d) :=
  (asIso ((relativeCohomologyFunctor ℚ ℚ d).map f.op)).toLinearEquiv.bijective

lemma model_test (X : TopCat.{0}) (d : ℕ) :
    IsZero (relativeCohomology ℚ ℚ (secondProductPair X (modelPair d)) ((d : ℤ)-1)) ∧
    ∀ a b : HC (secondProductPair X (modelPair d)) d,
      (∀ x, pull (secondProductFiberInclusion X (modelPair d) x) d a =
        pull (secondProductFiberInclusion X (modelPair d) x) d b) → a = b := by
  cases d with
  | succ k =>
    exact ⟨secondProduct_model_cohomology_below ℚ X k ℚ _ (by omega),
      secondProduct_model_cohomology_ext ℚ X k ℚ⟩
  | zero =>
    refine ⟨((P202.CohomologyPairs.negative ℚ ℚ).2 _ _ (by decide)).2,?_⟩
    intro a b h
    apply relativeZeroValue_ext ℚ ℚ
    intro z
    let f := secondProductFiberInclusion X (modelPair 0) z.1
    exact (relativeZeroValue_natural ℚ ℚ f a z.2).symm.trans
      ((congrArg (fun c => relativeZeroValue ℚ ℚ (modelPair 0) c z.2) (h z.1)).trans
        (relativeZeroValue_natural ℚ ℚ f b z.2))

def realCoordinates (n : ℕ) : E n ≃L[ℝ] (Fin (2*n) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    unfold E
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex,mul_comm])

def normalMap (g : S → E n) (hg : IsOpenEmbedding g) (x : S) :
    localPair S x ⟶ modelPair (2*n) :=
  ⟨TopCat.ofHom ⟨fun y => ⟨realCoordinates n (g y - g x)⟩,
    continuous_uliftUp.comp ((realCoordinates n).continuous.comp
      (hg.continuous.sub continuous_const))⟩,
    fun _ h e => h (hg.injective (sub_eq_zero.mp ((realCoordinates n).map_eq_zero_iff.mp e)))⟩

def tubular (g : S → E n) (hg : IsOpenEmbedding g) :
    diag S ⟶ secondProductPair (TopCat.of S) (modelPair (2*n)) :=
  ⟨TopCat.ofHom ⟨fun z => (z.1,(normalMap g hg z.1).map z.2),
    continuous_fst.prodMk (continuous_uliftUp.comp ((realCoordinates n).continuous.comp
      ((hg.continuous.comp continuous_snd).sub (hg.continuous.comp continuous_fst))))⟩,
    fun z hz => (normalMap g hg z.1).mapsTo hz⟩

lemma chart_test (g : S → E n) (hg : IsOpenEmbedding g) :
    IsZero (relativeCohomology ℚ ℚ (diag S) (((2*n : ℕ) : ℤ)-1)) ∧
    ∀ a b : HC (diag S) (2*n),
      (∀ x, pull (slice x) (2*n) a = pull (slice x) (2*n) b) → a = b := by
  let L := realCoordinates n
  let X := TopCat.of S
  let B := ThomClass.modelPair.{0} (2*n)
  let F := tubular g hg
  have ho : IsOpen B.subspace := isOpen_ne_fun continuous_uliftDown continuous_const
  have hl : IsOpenEmbedding (fun y : E n => ULift.up.{0} (L y)) :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp L.toHomeomorph.isOpenEmbedding
  have hi (j : ℤ) : IsIso ((relativeCohomologyFunctor ℚ ℚ j).map F.op) := by
    apply excise F (ho.preimage continuous_snd)
    · let e : S × E n ≃ₜ S × E n :=
        { toFun := fun z => (z.1,z.2 - g z.1)
          invFun := fun z => (z.1,z.2 + g z.1)
          left_inv := by intro z; simp
          right_inv := by intro z; simp
          continuous_toFun := continuous_fst.prodMk
            (continuous_snd.sub (hg.continuous.comp continuous_fst))
          continuous_invFun := continuous_fst.prodMk
            (continuous_snd.add (hg.continuous.comp continuous_fst)) }
      exact (IsOpenEmbedding.id.prodMap hl).comp
        (e.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hg))
    · intro z
      refine ⟨fun h => F.mapsTo h,fun h e => h ?_⟩
      change z.2 = z.1 at e
      change L (g z.2 - g z.1) = 0
      rw [e,sub_self,map_zero]
    · intro z hz
      refine ⟨(z.1,z.1),Prod.ext rfl (ULift.ext ?_)⟩
      change L (g z.1 - g z.1) = z.2.down
      rw [sub_self,map_zero]
      exact (not_not.mp hz).symm
  obtain ⟨hz,ht⟩ := model_test X (2*n)
  refine ⟨hz.of_iso (asIso ((relativeCohomologyFunctor ℚ ℚ _).map F.op)).symm,?_⟩
  intro a b h
  have hb := bij_pull F (2*n) (hi _)
  obtain ⟨a,rfl⟩ := hb.surjective a
  obtain ⟨b,rfl⟩ := hb.surjective b
  apply congrArg (pull F (2*n))
  apply ht
  intro x
  let f := normalMap g hg x
  have hf : IsIso ((relativeCohomologyFunctor ℚ ℚ (2*n : ℕ)).map f.op) := by
    apply excise f ho
    · exact hl.comp ((Homeomorph.subRight (g x)).isOpenEmbedding.comp hg)
    · intro y
      refine ⟨fun h => f.mapsTo h,fun h e => h ?_⟩
      change L (g y - g x) = 0
      change y = x at e
      rw [e,sub_self,map_zero]
    · intro y hy
      refine ⟨x,ULift.ext ?_⟩
      change L (g x - g x) = y.down
      rw [sub_self,map_zero]
      exact (not_not.mp hy).symm
  apply (bij_pull f _ hf).injective
  rw [pull_trans,pull_trans]
  specialize h x
  rw [pull_trans,pull_trans] at h
  exact h

variable (z : ∀ x : T, H (localPair T x) (2*n : ℕ))
    {f : S → T} {g : S → E n}

def Oriented (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) : Prop :=
  ∀ x : S, ∃ w : H (localPair S x) (2*n : ℕ),
    Betti.push (localMap f hf x) (2*n : ℕ) w = z (f x) ∧
    Betti.push (localMap g hg x) (2*n : ℕ) w = standardClass n (g x)

lemma slice_test (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (h : Oriented z hf hg)
    {a : HC (origin n) (2*n)} (ha : unitValue n a)
    {B : Pair.{0}} (i : diag S ⟶ B) (r : ∀ x : S, localPair T (f x) ⟶ B)
    (hi : ∀ x, slice x ≫ i = localMap f hf x ≫ r x) (b : HC B (2*n)) :
    pull i (2*n) b = pull (difference g hg) (2*n) a ↔
      ∀ x : S, ev _ _ (pull (r x) (2*n) b) (z (f x)) = 1 := by
  obtain ⟨v,hv,ha⟩ := ha
  have ev0 : ev _ _ a (standardClass n 0) = 1 := by rw [show standardClass n 0 = v from Relative.cls_rep hv]; exact ha
  have eq (x : S) : pull (slice x) (2*n) (pull i (2*n) b) =
      pull (slice x) (2*n) (pull (difference g hg) (2*n) a) ↔
      ev _ _ (pull (r x) (2*n) b) (z (f x)) = 1 := by
    obtain ⟨w,hw,hg'⟩ := h x
    have gen : IsGenerator ℚ w := (generator_of_iso _ _ w
      (at_bijective hg x _ rfl (2*n))).mp (hg'.symm ▸ standard_generator n (g x))
    have hu := unique_dual (P := localPair S x) (p := 2*n) gen
    have hr : ev _ _ (pull (slice x) (2*n) (pull (difference g hg) (2*n) a)) w = 1 := by
      rw [pull_trans,show slice x ≫ difference g hg = localMap g hg x ≫ translate (g x)
        from PairMap.ext _ _ rfl,← pull_trans,natural_eval,hg',natural_eval,translate_standard]
      exact ev0
    have hl : ev _ _ (pull (slice x) (2*n) (pull i (2*n) b)) w =
        ev _ _ (pull (r x) (2*n) b) (z (f x)) := by
      rw [pull_trans,hi,← pull_trans,natural_eval,hw]
    rw [← hl]
    exact ⟨fun e => e.symm ▸ hr,fun he => hu.unique he hr⟩
  exact ⟨fun e x => (eq x).mp (congrArg _ e),fun he =>
    (chart_test g hg).2 _ _ (fun x => (eq x).mpr (he x))⟩

lemma chart_section [T2Space T] (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (h : Oriented z hf hg) {a : HC (origin n) (2*n)} (ha : unitValue n a)
    {V : Set T} (hv : IsOpen V) (he : Set.range f = V) :
    IsZero (relativeCohomology ℚ ℚ (overBase V) (((2*n : ℕ) : ℤ)-1)) ∧
    ∃! b, Matches z V b := by
  have mem (x : S) : f x ∈ V := he ▸ Set.mem_range_self x
  let i : diag S ⟶ overBase V :=
    ⟨TopCat.ofHom ⟨fun t => ⟨(f t.1,f t.2),mem t.1⟩,
      (hf.continuous.prodMap hf.continuous).subtype_mk _⟩,
      fun _ ht e => ht (hf.injective e)⟩
  have hi (j : ℤ) : IsIso ((relativeCohomologyFunctor ℚ ℚ j).map i.op) := by
    apply excise i
    · exact (isOpen_ne_fun continuous_snd continuous_fst).preimage continuous_subtype_val
    · exact IsOpenEmbedding.of_comp _ (hv.preimage continuous_fst).isOpenEmbedding_subtypeVal
        (hf.prodMap hf)
    · intro t
      exact ⟨fun h => i.mapsTo h,fun h e => h (congrArg f e)⟩
    · intro y hy
      have h1 : y.val.1 ∈ Set.range f := he.symm ▸
        (show y.val.1 ∈ V from y.property)
      obtain ⟨x,hx⟩ := h1
      exact ⟨(x,x),Subtype.ext (Prod.ext hx (hx.trans (not_not.mp hy).symm))⟩
  refine ⟨(chart_test g hg).1.of_iso (asIso ((relativeCohomologyFunctor ℚ ℚ _).map i.op)),?_⟩
  have hb := bij_pull i (2*n) (hi _)
  obtain ⟨b,eb⟩ := hb.surjective (pull (difference g hg) (2*n) a)
  have test := slice_test z hf hg h ha i (fun x => overSlice (f x) (mem x))
    (fun _ => PairMap.ext _ _ rfl)
  refine ⟨b,?_,fun c hc => hb.injective (((test c).mpr (fun x => hc _ (mem x))).trans eb.symm)⟩
  intro y hy
  obtain ⟨x,rfl⟩ := (show y ∈ Set.range f by rw [he]; exact hy)
  exact (test b).mp eb x
end Charts

open ComplexPoints ComplexPoints.Holomorphic ComplexPoints.Holomorphic.Descent
variable {X : Variety} {M : Model X (full X)} {n : ℕ}

def localTop (D : PD M n) (x : Points X) : H (localPair (Points X) x) (2*n : ℕ) :=
  Betti.push (point (full X) x (fun h => h trivial)) (2*n : ℕ) D.top

lemma oriented_patch (D : PD M n) {U : Variety} (j : U ⟶ X) (p : U ⟶ A n)
    (hj : IsOpenImmersion j.left) (hp : Etale p.left) (V : Set (Points U))
    (hf : IsOpenEmbedding (fun y : V => M.incl (Analytification.push j y.val)))
    (hg : IsOpenEmbedding (fun y : V => coords n (Analytification.push p y.val))) :
    Oriented (localTop D) hf hg := by
  intro x
  obtain ⟨w,hw,he⟩ := D.positive U j p hj hp V x hf hg
  exact ⟨w,hw,(Relative.cls_rep he).symm⟩

lemma restrict_open {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (g : S → T)
    {B V : Set S} (hb : IsOpen B) (ho : IsOpen V) (sub : B ⊆ V)
    (hg : IsOpenEmbedding (fun y : V => g y.val)) :
    IsOpenEmbedding (fun y : B => g y.val) :=
  hg.comp (IsOpenEmbedding.of_comp (Set.inclusion sub) ho.isOpenEmbedding_subtypeVal
    hb.isOpenEmbedding_subtypeVal)

theorem diagonal_class (D : PD M n) (hx : good X) (hs : SmoothOfRelativeDimension n X.hom)
    {a : HC (origin n) (2*n)} (ha : unitValue n a) :
    ∃ u, fiberValues D u ∧ coordinates M a u := by
  let : CompactSpace (Points X) := M.compact
  let : T2Space (Points X) := M.separated
  have cover (x : Points X) : ∃ U : Set (Points X), IsOpen U ∧ x ∈ U ∧
      LocalSection (localTop D) U := by
    have hx' : x ∈ Set.range M.incl := by
      rw [M.image]
      exact fun h => h trivial
    obtain ⟨y,rfl⟩ := hx'
    obtain ⟨U,j,p,hu,hj,⟨t,rfl⟩,hp⟩ := (smoothCharts X n hx hs).2.2 y
    obtain ⟨V,ho,ht,hg⟩ := coord_patch p hu hp t
    let f := fun y : Points U => M.incl (Analytification.push j y)
    have hf : IsOpenEmbedding f := M.embedding.comp (openMaps j hj)
    refine ⟨f '' V,hf.isOpenMap V ho,⟨t,ht,rfl⟩,?_⟩
    intro W hw hW
    let B := f ⁻¹' W
    have hb : IsOpen B := hw.preimage hf.continuous
    have sub : B ⊆ V := by
      intro b h
      obtain ⟨c,hc,e⟩ := hW h
      exact hf.injective e ▸ hc
    have hg' : IsOpenEmbedding (fun y : B => coords n (Analytification.push p y.val)) :=
      restrict_open (fun y => coords n (Analytification.push p y)) hb ho sub hg
    have hf' := hf.comp hb.isOpenEmbedding_subtypeVal
    refine chart_section (localTop D) hf' hg' (oriented_patch D j p hj hp B hf' hg') ha hw ?_
    apply Set.ext
    intro b
    constructor
    · rintro ⟨c,rfl⟩
      exact c.property
    · intro h
      obtain ⟨c,_,rfl⟩ := hW h
      exact ⟨⟨c,h⟩,rfl⟩
  obtain ⟨u,hu⟩ := global_section (localTop D) cover
  refine ⟨u,fun x => hu (M.incl x),?_⟩
  intro U j p hj hp V f g hf hg
  exact (slice_test (localTop D) hf hg (oriented_patch D j p hj hp V hf hg) ha
    (square f hf) (fun x => slice (f x)) (fun _ => PairMap.ext _ _ rfl) u).mpr
    (fun x => hu (f x))

namespace Projection
open Shuffles P202Specs.AlexanderWhitney P202Specs.ShuffleModel P202Specs.CupProduct
open P202.ShuffleBoundary.LatticePath
open scoped Simplicial
variable {d : ℕ} {T : TopCat.{0}}

def verticalFirst (d : ℕ) : LatticePath d d := transpose (extendPath d d (zeroLeft 0))

lemma vertical_sign (hd : Even d) : (verticalFirst d).sign = 1 := by
  rw [verticalFirst,transpose_sign,extend_sign,P202.ShuffleModel.zeroLeft_sign]
  simp [Even.neg_one_pow (hd.mul_right d)]

def back (s : LatticePath d d) : ⦋d⦌ ⟶ ⦋d⦌ :=
  intervalInclusion d d (d+d) le_rfl ≫ SimplexCategory.Hom.mk s.horizontal

lemma back_unique (s : LatticePath d d) (h : Function.Injective (back s).toOrderHom) :
    s = verticalFirst d := by
  have he : (back s).toOrderHom = OrderHom.id := by
    apply DFunLike.ext
    intro i
    let f := (back s).toOrderHom
    let e := Equiv.ofBijective f ⟨h,Finite.surjective_of_injective h⟩
    have hh : ∀ j : Fin (d+1), j.val ≤ (e j).val := mono_bound f h
    apply Fin.ext
    refine Nat.le_antisymm ?_ (hh i)
    by_contra! hlt
    have he := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => hh j) ⟨i,Finset.mem_univ _,hlt⟩
    exact ne_of_lt he (e.sum_comp Fin.val).symm
  have eq (i : Fin (d+d+1)) (hi : d ≤ i.val) : (s.horizontal i).val = i.val-d := by
    let j : Fin (d+1) := ⟨i.val-d,by omega⟩
    have e : (intervalInclusion d d (d+d) le_rfl).toOrderHom j = i :=
      Fin.ext (Nat.add_sub_of_le hi)
    have u := DFunLike.congr_fun he j
    change s.horizontal ((intervalInclusion d d (d+d) le_rfl).toOrderHom j) = j at u
    rw [e] at u
    exact congrArg Fin.val u
  have hg : Good (k := 0) (l := 0) d d (transpose s) := by
    constructor
    · intro i hi
      change (s.vertical i).val = i.val
      let k : Fin (d+d+1) := ⟨d,by omega⟩
      have hk : (s.horizontal k).val = d-d := eq k le_rfl
      have hm := s.horizontal.monotone (show i ≤ k from hi)
      have := s.rank i
      omega
    · intro i hi _
      exact eq i hi
  obtain ⟨t,ht⟩ := good_extend hg
  rw [P202.ShuffleModel.zeroLeft_unique 0 t] at ht
  exact (transpose_transpose s).symm.trans (congrArg transpose ht.symm)

def basepoint (σ : Simplex T d) : T :=
  simplexEquiv T d σ (.single 0)

lemma vertical_front (σ τ : Simplex T d) :
    interval (shuffleSimplex (verticalFirst d) σ τ) 0 d (by omega) =
      postSimplex (slice (basepoint σ)).map d τ := by
  apply (simplexEquiv _ _).injective
  ext z
  rw [P202.AlexanderWhitney.interval_continuous,ContinuousMap.comp_apply,
    P202.ShuffleModel.simplex_formula]
  erw [P202.SingularChains.simplexEquiv_postcomp]
  let u := (intervalInclusion 0 d (d+d) (by omega)).toOrderHom
  have hv : (verticalFirst d).vertical ∘ u = id := by
    funext i
    apply Fin.ext
    have hu : (u i).val = i.val := Nat.zero_add _
    exact ((extend_good d d (zeroLeft 0)).1 (u i) (hu.le.trans (Nat.le_of_lt_succ (show i.val < d+1 from i.isLt)))).trans hu
  have hh : (verticalFirst d).horizontal ∘ u = fun _ => 0 := by
    funext i
    apply Fin.ext
    have hu : (u i).val = i.val := Nat.zero_add _
    have h := (verticalFirst d).rank (u i)
    have e : (verticalFirst d).vertical (u i) = i := congrFun hv i
    rw [e] at h
    exact show ((verticalFirst d).horizontal (u i)).val = 0 by omega
  change (simplexEquiv T _ σ ((z.map u).map (verticalFirst d).horizontal),
    simplexEquiv T _ τ ((z.map u).map (verticalFirst d).vertical)) = (basepoint σ,simplexEquiv T _ τ z)
  rw [← Convexity.StdSimplex.map_comp,← Convexity.StdSimplex.map_comp,hh,hv,
    Convexity.StdSimplex.map_const,Convexity.StdSimplex.map_id]
  rfl

lemma first_back (s : LatticePath d d) (σ τ : Simplex T d) :
    postSimplex (firstProjection T T) d
      (interval (shuffleSimplex s σ τ) d d le_rfl) =
    (TopCat.toSSet.obj T).map (back s).op σ := by
  have hx : postSimplex (firstProjection T T) _ (shuffleSimplex s σ τ) =
      (TopCat.toSSet.obj T).map (Quiver.Hom.op (SimplexCategory.Hom.mk s.horizontal : ⦋d+d⦌ ⟶ ⦋d⦌)) σ := by
    apply (simplexEquiv T _).injective
    ext z
    exact congrArg Prod.fst (P202.ShuffleModel.simplex_formula s σ τ z)
  rw [P202.AlexanderWhitney.post_interval,hx]
  simp only [back,interval,op_comp,Functor.map_comp]
  rfl

lemma vertical_back : back (verticalFirst d) = 𝟙 _ := by
  ext i
  change Fin (d+1) at i
  have h := (extend_good d d (zeroLeft 0)).2
    ((intervalInclusion d d (d+d) le_rfl).toOrderHom i)
    (show d ≤ d+i.val by omega) (show d+i.val ≤ d+d by omega)
  exact h.trans (show d+i.val-d = i.val by omega)

open P202.CapProducts
lemma vertical_only (hd : Even d) (a : Cochain ℚ (productSpace T T) d)
    {b : Cochain ℚ T d} (hb : Normal b) (σ τ : Simplex T d) :
    pullback ℚ (firstProjection T T) d b
      (capAt ℚ (productSpace T T) d _ d rfl a (shuffleGenerator ℚ σ τ)) =
    pullback ℚ (slice (basepoint σ)).map d a (Finsupp.single τ 1) *
      b (Finsupp.single σ 1) := by
  simp only [shuffleGenerator,map_sum,map_zsmul,capAt_single,one_mul,map_smul,smul_eq_mul,
    pull_single,first_back]
  rw [Finset.sum_eq_single (verticalFirst d)]
  · rw [vertical_sign hd,one_smul,vertical_front,vertical_back,op_id,CategoryTheory.Functor.map_id]
    rfl
  · intro s _ h
    rw [hb _ (fun he => h (back_unique s he)),mul_zero,smul_zero]
  · simp

lemma project_cap (hd : Even d) (a : Cochain ℚ (productSpace T T) d)
    {b : Cochain ℚ T d} (hb : Normal b) (c t : Chains ℚ T d)
    (h : ∀ x : T, pullback ℚ (slice x).map d a t = 1) :
    pullback ℚ (firstProjection T T) d b
      (capAt ℚ (productSpace T T) d _ d rfl a
        (shuffleComponent ℚ T T d d (c ⊗ₜ[ℚ] t))) = b c := by
  let F := ((pullback ℚ (firstProjection T T) d b).comp
    (capAt ℚ (productSpace T T) d _ d rfl a)).comp (shuffleComponent ℚ T T d d)
  suffices (TensorProduct.curry F).flip t = b from LinearMap.congr_fun this c
  apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ T d)).ext
  intro σ
  let G := (pullback ℚ (slice (basepoint σ)).map d a).smulRight (b (Finsupp.single σ 1))
  have he : TensorProduct.curry F (Finsupp.single σ 1) = G := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℚ (Chains ℚ T d)).ext
    intro τ
    simp only [Finsupp.coe_basisSingleOne,TensorProduct.curry_apply,F,LinearMap.comp_apply,
      P202.ShuffleBoundary.component_basis]
    exact vertical_only hd a hb σ τ
  rw [Finsupp.coe_basisSingleOne,LinearMap.flip_apply,he]
  simp [G]
  exact (congrArg (· * b (Finsupp.single σ 1)) (h (basepoint σ))).trans (one_mul _)

open HomologicalComplex

abbrev ambient (X : Variety) := (box (full X) (full X)).unionPair
def fstMap (X : Variety) : ambient X ⟶ full X :=
  ⟨firstProjection _ _,fun _ h => (h.elim (fun e => e trivial) (fun e => e trivial)).elim⟩

lemma project_top (D : PD M n) {u : HC (diag (Points X)) (2*n)} (hu : fiberValues D u)
    (A : CapProducts.PairProducts.{0,0} ℚ) (K : Cross.{0}) :
    Betti.push (fstMap X) (2*n : ℕ)
      (act A (ambient X) (2*n) (2*n) (forget ℚ (diag (Points X)) (2*n) u)
        (cross K (full X) (full X) (2*n) (2*n) D.top D.top)) = D.top := by
  let d := 2*n
  let P := diag (Points X)
  obtain ⟨c,hc⟩ := exists_rep (full X) d D.top
  obtain ⟨a,_,rfl⟩ := relative_normal_exists P d u
  let v := relativeCocycleValue ℚ P d a
  have test (x : Points X) : pullback ℚ (slice x).map d v c = 1 := by
    have hx : x ∈ Set.range M.incl := by rw [M.image]; exact fun h => h trivial
    obtain ⟨x,rfl⟩ := hx
    let f := point (full X) _ (outside M x)
    have e := hu x
    erw [natural_eval] at e
    have hr := Relative.rep_push (slice (M.incl x)) (Relative.rep_push f hc)
    refine Eq.trans ?_ ((evaluate_rep P d a hr).symm.trans e)
    have idc : ((chainMap ℚ ℚ f.map).f d).hom c = c := by
      change ((chainMap ℚ ℚ (𝟙 (full X).space)).f d).hom c = c
      have he := (SingularChains.chainFunctor ℚ ℚ).map_id (full X).space
      exact congrArg (fun g => (g.f d).hom c) he
    rw [idc]
    rfl
  let l := relativeToAbsolute ℚ ℚ P
  let a' := cyclesMap l (d : ℤ) a
  have hf : forget ℚ P d ((relativeCochains ℚ ℚ P).homologyπ _ a) =
      (ordinaryCochains ℚ ℚ P.space).homologyπ _ a' :=
    congrArg (fun g => g a) (homologyπ_naturality l _)
  have hv : cocycleValue ℚ P.space d a' = v :=
    congrArg (fun y => ordinaryCochainsEquiv ℚ ℚ P.space d y)
      (congrArg (fun g => g a) (cyclesMap_i l (d : ℤ)))
  have hr := cap_rep A (ambient X) (p := d) (k := d) rfl a'
    (K.shuffle (full X) (full X) d d c c _ _ hc hc)
  erw [hv] at hr
  have hp := Relative.rep_push (fstMap X) hr
  erw [hf]
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℚ _).mp
  intro φ
  obtain ⟨b,rfl⟩ := (Duality.evaluate (full X) d).surjective φ
  obtain ⟨b,hb,rfl⟩ := relative_normal_exists (full X) d b
  rw [map_sub]
  apply sub_eq_zero.mpr
  refine (evaluate_rep _ _ b hp).trans (Eq.trans ?_ (evaluate_rep _ _ b hc).symm)
  exact project_cap (T := (full X).space) (even_two_mul n) v hb c c test

end Projection

namespace Neighborhood
open Thickening P202.Cellular P202Specs.RelativeParametrizations.Simplicial
variable {m : ℕ} {K : P202.Cellular.AbstractSimplicialComplex (Fin m)}
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

def blend (x y : K.Realization) (h : y.val.weights.support ⊆ x.val.weights.support)
    (t : unitInterval) : K.Realization :=
  ⟨Convexity.convexCombPair (1 - (t : ℝ)) (t : ℝ)
    (sub_nonneg.mpr t.2.2) t.2.1 (by ring) x.val y.val, by
    apply K.face x.property _ (Convexity.StdSimplex.support_weights_nonempty _)
    rw [Convexity.StdSimplex.weights_convexCombPair]
    exact Finsupp.support_add.trans (Finset.union_subset Finsupp.support_smul
      (Finsupp.support_smul.trans h))⟩

lemma same_face (f g : C(S,K.Realization))
    (h : ∀ s, (g s).val.weights.support ⊆ (f s).val.weights.support) :
    f.Homotopic g := by
  refine ⟨⟨⟨fun z => blend (f z.2) (g z.2) (h z.2) z.1,?_⟩,?_,?_⟩⟩
  · apply (P202.Topology.finiteRealization_coordinateEmbedding K (Set.toFinite _)).continuous_iff.mpr
    apply continuous_pi
    intro v
    change Continuous (fun z : unitInterval × S =>
      (blend (f z.2) (g z.2) (h z.2) z.1).val.weights v)
    simp only [blend, Convexity.StdSimplex.weights_convexCombPair,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((P202.Topology.continuous_realization_weight K v).comp
        (f.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).mul
        ((P202.Topology.continuous_realization_weight K v).comp
          (g.continuous.comp continuous_snd)))
  · intro x
    apply Subtype.ext
    change (blend (f x) (g x) (h x) 0).val = _
    simp [blend]
  · intro x
    apply Subtype.ext
    change (blend (f x) (g x) (h x) 1).val = _
    simp [blend]

def near (e : T ≃ₜ K.Realization) : Set (T × T) :=
  {z | ∀ v, (e z.2).val.weights v < (e z.1).val.weights v + 1 / (m+1 : ℝ)}

lemma near_open (e : T ≃ₜ K.Realization) : IsOpen (near e) := by
  unfold near
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun v =>
    isOpen_lt ((P202.Topology.continuous_realization_weight K v).comp
      (e.continuous.comp continuous_snd))
      (((P202.Topology.continuous_realization_weight K v).comp
        (e.continuous.comp continuous_fst)).add continuous_const)

lemma near_self (e : T ≃ₜ K.Realization) (x : T) : (x,x) ∈ near e := by
  intro v
  exact lt_add_of_pos_right _ (by positivity)

lemma near_homotopic (e : T ≃ₜ K.Realization) (f g : C(S,T))
    (h : ∀ s, (f s,g s) ∈ near e) : g.Homotopic f := by
  let F := (⟨e,e.continuous⟩ : C(T,K.Realization)).comp f
  let G := (⟨e,e.continuous⟩ : C(T,K.Realization)).comp g
  have h1 : Continuous (fun x : S => ((1 : unitInterval),G x)) :=
    continuous_const.prodMk G.continuous
  have h2 : Continuous (fun z : unitInterval × S => (z.1,G z.2)) :=
    continuous_fst.prodMk (G.continuous.comp continuous_snd)
  have h3 := (continuous_shrink K).comp h1
  have h4 := (continuous_shrink K).comp h2
  let L : C(S,K.Realization) := ⟨fun x => shrink 1 (G x),
    h3⟩
  have hg : G.Homotopic L :=
    ⟨⟨⟨fun z => shrink z.1 (G z.2),
      h4⟩,
      fun _ => shrink_zero _,fun _ => rfl⟩⟩
  have hf : F.Homotopic L := by
    apply same_face
    intro x v hv
    by_contra hn
    apply Finsupp.mem_support_iff.mp hv
    change cut 1 (G x) v / _ = 0
    have he : (e (f x)).val.weights v = 0 := Finsupp.notMem_support_iff.mp hn
    have ht := h x v
    change (e (g x)).val.weights v < (e (f x)).val.weights v + _ at ht
    rw [he,zero_add] at ht
    have hc : cut 1 (G x) v = 0 := max_eq_right (sub_nonpos.mpr ht.le)
    rw [hc,zero_div]
  obtain ⟨H⟩ := hg.trans hf.symm
  exact ⟨⟨⟨fun z => e.symm (H z),e.symm.continuous.comp H.continuous⟩,
    fun x => (congrArg e.symm (H.map_zero_left x)).trans (e.symm_apply_apply _),
    fun x => (congrArg e.symm (H.map_one_left x)).trans (e.symm_apply_apply _)⟩⟩

open HomologicalComplex
lemma cap_support (D : TwoSubspaces.{0}) (ho : D.IsOpen)
    (U : Set D.space) (hu : IsOpen U) (hs : D.leftᶜ ⊆ U)
    (g : D.rightPair ⟶ D.rightPair)
    (hg : ∀ (S : Pair.{0}) (i : S ⟶ D.rightPair), (∀ x, i.map x ∈ U) →
      ∀ j, Betti.push i j = Betti.push (i ≫ g) j)
    (A : CapProducts.PairProducts.{0,0} ℚ) (d : ℕ) (u : HC D.leftPair d)
    (x : H D.rightPair (d+d : ℕ)) :
    act A D.rightPair d d (forget ℚ D.leftPair d u) x =
      Betti.push g d (act A D.rightPair d d (forget ℚ D.leftPair d u) x) := by
  have hsub : Uᶜ ⊆ D.unionPair.subspace := fun _ h => Or.inl (by
    by_contra he
    exact h (hs he))
  let E : Excision.Data := ⟨D.unionPair,Uᶜ,hsub,by
    rw [hu.isClosed_compl.closure_eq,(ho.1.union ho.2).interior_eq]
    exact hsub⟩
  let L : TwoSubspaces := ⟨E.excised.space,Subtype.val ⁻¹' D.left,Subtype.val ⁻¹' D.right⟩
  let i : L.Map D :=
    ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h,fun _ h => h⟩
  have hi := hg L.rightPair i.rightMap (fun x => not_not.mp x.property)
  have hL := openComparisonThm L ⟨ho.1.preimage continuous_subtype_val,
    ho.2.preimage continuous_subtype_val⟩
  have hD := openComparisonThm D ho
  obtain ⟨B⟩ := mixedProductsThm.{0}
  have hexc (j : ℤ) : Function.Surjective (Betti.push i.unionMap j) := by
    have := (excisionThm E).1
    have : IsIso ((relativeHomologyFunctor ℚ ℚ j).map E.inclusion) :=
      inferInstanceAs (IsIso (homologyMap (relativeMap (ordinaryFunctor ℚ ℚ) E.inclusion) j))
    exact (asIso ((relativeHomologyFunctor ℚ ℚ j).map E.inclusion)).toLinearEquiv.surjective
  let j : ℤ := (d+d : ℕ)
  let k := j - d
  have he (y : H D.unionPair j) :
      B.cap D hD d j u y = Betti.push g k (B.cap D hD d j u y) := by
    obtain ⟨t,rfl⟩ := hexc j y
    rw [← B.natural hL hD i,Cap.push_comp,← hi]
  have hc := Cap.mixed_absolute B A D hD (Set.Subset.rfl : D.right ⊆ D.right) d j u x
  have hid (z : H D.rightPair k) :
      Betti.push (Cap.enlarge (Set.Subset.rfl : D.right ⊆ D.right)) k z = z := by
    change Betti.push (𝟙 D.rightPair) k z = z
    unfold Betti.push
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hid] at hc
  have fixed (r : ℤ) (e : k = r) (w : H D.rightPair k) (hw : w = Betti.push g k w) :
      (e ▸ w : H D.rightPair r) = Betti.push g r (e ▸ w) := by subst r; exact hw
  apply fixed d (by dsimp [k,j]; omega)
  rw [← hc]
  exact he _

open Projection

lemma retract_cap (D : PD M n) (A : CapProducts.PairProducts.{0,0} ℚ)
    (u : HC (diag (Points X)) (2*n)) (x : H (ambient X) (2*n+2*n : ℕ)) :
    act A (ambient X) (2*n) (2*n) (forget ℚ (diag (Points X)) (2*n) u) x =
      Betti.push (fstMap X ≫ diagonal X) (2*n : ℕ)
        (act A (ambient X) (2*n) (2*n) (forget ℚ (diag (Points X)) (2*n) u) x) := by
  let : T2Space (Points X) := M.separated
  obtain ⟨m,K,_,e,_⟩ := M.finite
  let E : Points X ≃ₜ K.Realization := e
  let B : TwoSubspaces := ⟨(ambient X).space,(diag (Points X)).subspace,(ambient X).subspace⟩
  have emp : IsEmpty (ambient X).sub :=
    ⟨fun z => z.property.elim (fun h => h trivial) (fun h => h trivial)⟩
  have ho : B.IsOpen := by
    refine ⟨isOpen_ne_fun continuous_snd continuous_fst,?_⟩
    rw [show B.right = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      (fun z h => emp.false ⟨z,h⟩)]
    exact isOpen_empty
  have hs : B.leftᶜ ⊆ near E := by
    intro z hz
    have h : z.2 = z.1 := not_not.mp hz
    exact (show (z.1,z.2) ∈ near E by rw [h]; exact near_self E _)
  apply cap_support B ho (near E) (near_open E) hs (fstMap X ≫ diagonal X) _ A (2*n) u x
  intro S i hi j
  let f : C(S.space,Points X) := ⟨fun z => (i.map z).1,
    continuous_fst.comp i.map.hom.continuous⟩
  let g : C(S.space,Points X) := ⟨fun z => (i.map z).2,
    continuous_snd.comp i.map.hom.continuous⟩
  obtain ⟨H⟩ := near_homotopic E f g hi
  apply Cap.push_homotopy
  refine ⟨⟨⟨fun z => (f z.2,H z),
    (f.continuous.comp continuous_snd).prodMk H.continuous⟩,?_,?_⟩,
    fun _ z => (emp.false ⟨_,i.mapsTo z.property⟩).elim⟩
  · intro z
    exact Prod.ext rfl (H.map_zero_left z)
  · intro z
    exact Prod.ext rfl (H.map_one_left z)

end Neighborhood

theorem diagonal_cap (D : PD M n) {u : HC (diag (Points X)) (2*n)}
    (hu : fiberValues D u) : capIdentity D u := by
  intro A C
  apply Shuffles.cast_heq (Projection.ambient X) _ _ (by omega)
  change act A (Projection.ambient X) (2*n) (2*n) _ _ = _
  rw [Neighborhood.retract_cap D A u,← Cap.push_comp,Projection.project_top D hu]

theorem constructionThm : construction := by
  obtain ⟨a,ha⟩ := normalProductThm
  refine ⟨a,ha,?_⟩
  intro X n hp hs
  obtain ⟨M,hm,⟨D⟩⟩ := projectiveDuality hp hs
  obtain ⟨u,hu,hc⟩ := diagonal_class D (modelsThm X hp).1 hs (ha.1 n)
  exact ⟨M,hm,D,u,hu,hc,diagonal_cap D hu⟩

end GeoVolumeTwo.Betti.Thom
