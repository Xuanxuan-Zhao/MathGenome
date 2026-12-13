import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiPush
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiFundamental
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiEtaleRank
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.BettiEtaleCount
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EtaleMorphisms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Topology Set
open P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open GeoVolumeTwo.Analytification GeoVolumeTwo.BettiTriangulation
namespace GeoVolumeTwo.Betti.ProperPush
open Fundamental

theorem aboveDimension {Y : Variety} {Q : Pair.{0}} (N : Model Y Q)
    {e k : ℕ} (hy : IntegralDim Y e) (hk : 2*e < k) : Subsingleton (H Q k) := by
  have := hy.1.1
  apply Boundary.finite_vanish Q N.finite
  intro U ho hn f hc hi hm
  have hr (t : U) : f t ∈ range N.incl := N.image.symm ▸ hm t
  choose g hg using hr
  have hc' : Continuous g := N.embedding.toIsEmbedding.isInducing.continuous_iff.mpr
    (by rw [show N.incl ∘ g = f from funext hg]; exact hc)
  have hi' : Function.Injective g := fun x y h =>
    hi ((hg x).symm.trans ((congrArg N.incl h).trans (hg y)))
  have hd : topologicalKrullDim (univ : Set Y.left) ≤ e :=
    ((IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ Y.left).isHomeomorph).trans hy.2.2).le
  exact hk.not_ge (dimension_open (X := Y) isOpen_univ.isLocallyClosed hd ho hn g hc' hi'
    (fun _ => trivial))

theorem dropThm : drop := by
  intro X Y f d e hx hy hp hf he P Q M N F hF z hz
  exact (aboveDimension N hy (k := 2*d) (by omega)).elim _ _

theorem byValues {Y U : Variety} {d n : ℕ} (hy : IntegralDim Y d)
    (j : U ⟶ Y) (hj : IsOpenImmersion j.left) (hd : DenseRange j.left)
    (hs : SmoothOfRelativeDimension d U.hom)
    {P Q : Pair.{0}} (N : Model Y Q) (F : P ⟶ Q)
    (z : H P (2*d : ℕ)) (w : H Q (2*d : ℕ))
    (h : ∀ y : Points U,
      valueAt N d (Betti.push F (2*d : ℕ) z) (Analytification.push j y) =
      (n : ℚ) • valueAt N d w (Analytification.push j y)) :
    Betti.push F (2*d : ℕ) z = (n : ℚ) • w := by
  have := hy.2.1
  have hne : Nonempty U.left := hd.nonempty
  apply determinationThm Y U j Q N d hy.1 hj hs (complement_drop j hy hj hne)
  intro y
  rw [h]
  simp only [valueAt, map_smul]

open P202.CompactOrientation P202.LocalOrientation
open scoped Classical

/-- No manifold hypothesis on the ambient space is needed for a finite fibre. -/
lemma detectFinite {T : Type} [TopologicalSpace T] [T2Space T] {K : Set T}
    (hK : K.Finite) (j : ℕ) (a b : SupportedGroup ℚ T K j)
    (h : ∀ x, ∀ hx : x ∈ K, restrictPoint ℚ hx j a = restrictPoint ℚ hx j b) : a = b := by
  induction K, hK using Set.Finite.induction_on with
  | empty =>
    exact (ModuleCat.isZero_iff_subsingleton.mp (emptySupport_isZero ℚ j)).elim a b
  | @insert x K hx hK ih =>
    revert a b
    rw [← singleton_union]
    intro a b h
    apply (supportGluing ℚ {x} K isCompact_singleton hK.isCompact).1 j _ a b
    · have e := h x (Or.inl (mem_singleton x))
      exact e
    · apply ih
      intro y hy
      rw [restrictPoint_supportLinear, restrictPoint_supportLinear]
      exact h y _
    · rw [show ({x} : Set T) ∩ K = ∅ from disjoint_iff_inter_eq_empty.mp
        (disjoint_singleton_left.mpr hx)]
      exact emptySupport_isZero ℚ _

/-- A supported class is the sum of any individual contributions that
have the right value at their own point and vanish at the other points. -/
lemma sumOfSheets {T : Type} [TopologicalSpace T] [T2Space T] {K : Set T}
    {n : ℕ} (e : K ≃ Fin n) (j : ℕ) (a : SupportedGroup ℚ T K j)
    (c : K → SupportedGroup ℚ T K j)
    (hc : ∀ x y : K, restrictPoint ℚ y.property j (c x) =
      if x = y then restrictPoint ℚ y.property j a else 0)
    {G : Type} [AddCommGroup G] [Module ℚ G]
    (L : SupportedGroup ℚ T K j →ₗ[ℚ] G) (w : G) (hl : ∀ x, L (c x) = w) :
    L a = (n : ℚ) • w := by
  classical
  let : Fintype K := Fintype.ofEquiv _ e.symm
  have ha : a = ∑ x : K, c x := by
    apply detectFinite (Set.toFinite K)
    intro y hy
    rw [map_sum]
    change _ = ∑ x : K, restrictPoint ℚ (⟨y,hy⟩ : K).property j (c x)
    rw [Finset.sum_eq_single (⟨y,hy⟩ : K)]
    · exact ((hc ⟨y,hy⟩ ⟨y,hy⟩).trans (ite_eq_left rfl)).symm
    · intro x _ hne
      exact (hc x ⟨y,hy⟩).trans (ite_eq_right hne)
    · simp
  rw [ha, map_sum]
  simp [hl, Fintype.card_congr e, Nat.cast_smul_eq_nsmul]


lemma composite {P Q S : Pair.{0}} (i : P ⟶ Q) (j : Q ⟶ S)
    (n : ℕ) (a : H P n) :
    Betti.push j n (Betti.push i n a) = Betti.push (i ≫ j) n a := by
  unfold Betti.push
  rw [CategoryTheory.Functor.map_comp]
  rfl

def fibre {P Q : Pair.{0}} (F : P ⟶ Q) (y : Q.space) : Set P.space :=
  F.map ⁻¹' {y}

def toFibre {P Q : Pair.{0}} (F : P ⟶ Q) {y : Q.space} (hy : y ∉ Q.subspace) :
    P ⟶ supportedPair P.space (fibre F y) :=
  ⟨𝟙 _, fun _ hx (h : F.map _ = y) => hy (h ▸ F.mapsTo hx)⟩

def fromFibre {P Q : Pair.{0}} (F : P ⟶ Q) (y : Q.space) :
    supportedPair P.space (fibre F y) ⟶ localPair Q.space y :=
  ⟨F.map, fun _ hx => hx⟩

/-- A chart at x that maps isomorphically onto a target chart can be
used as a relative cycle with support in the whole fibre. -/
def Sheet {P Q : Pair.{0}} (F : P ⟶ Q) (y : Q.space) (x : fibre F y)
    (j : ℕ) (z : H P j) (w : H Q j) (hy : y ∉ Q.subspace) : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (t : T)
    (i : localPair T t ⟶ supportedPair P.space (fibre F y)) (u : H (localPair T t) j),
    i.map t = x.val ∧
    Betti.push (i ≫ pointMap x.property) j u =
      Betti.push (toFibre F hy ≫ pointMap x.property) j z ∧
    Betti.push (i ≫ fromFibre F y) j u = Betti.push (point Q y hy) j w

theorem localDegree {P Q : Pair.{0}} [T2Space P.space] (F : P ⟶ Q)
    (y : Q.space) (hy : y ∉ Q.subspace) {n : ℕ} (e : fibre F y ≃ Fin n)
    (j : ℕ) (z : H P j) (w : H Q j)
    (h : ∀ x, Sheet F y x j z w hy) :
    Betti.push (point Q y hy) j (Betti.push F j z) =
      (n : ℚ) • Betti.push (point Q y hy) j w := by
  choose T top t i u hi hu hw using h
  let c := fun x => Betti.push (i x) j (u x)
  rw [composite]
  change Betti.push (toFibre F hy ≫ fromFibre F y) j z = _
  rw [← composite]
  apply sumOfSheets e j _ c
  · intro x b
    change Betti.push (pointMap b.property) j (Betti.push (i x) j (u x)) = _
    rw [composite]
    split
    · subst b
      rw [hu, ← composite]
      rfl
    · rename_i hne
      have hr : ∀ s, (i x ≫ pointMap b.property).map s ∈ (localPair P.space b.val).subspace := by
        intro s
        change (i x).map s ≠ b.val
        intro he
        by_cases hs : s = t x
        · exact hne (Subtype.ext ((hi x).symm.trans (hs ▸ he)))
        · exact (i x).mapsTo hs (he.symm ▸ b.property)
      unfold Betti.push
      rw [P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset ℚ ℚ _ hr]
      rfl
  · intro x
    exact (composite (i x) _ j _).trans (hw x)

variable {X Y U V : Variety} {P Q : Pair.{0}} {d : ℕ}
open Analytification

lemma square {f : X ⟶ Y} {i : V ⟶ X} {j : U ⟶ Y} {p : V ⟶ U}
    (h : IsPullback i.left p.left f.left j.left) (v : Points V) :
    Analytification.push f (Analytification.push i v) =
    Analytification.push j (Analytification.push p v) := by
  apply Over.OverMorphism.ext
  change ((v : origin ⟶ V).left ≫ i.left) ≫ f.left =
    ((v : origin ⟶ V).left ≫ p.left) ≫ j.left
  rw [Category.assoc, h.w, Category.assoc]

lemma liftPoint {f : X ⟶ Y} {i : V ⟶ X} {j : U ⟶ Y} {p : V ⟶ U}
    (h : IsPullback i.left p.left f.left j.left) (x : Points X) (y : Points U)
    (he : Analytification.push f x = Analytification.push j y) :
    ∃ v : Points V, Analytification.push i v = x ∧ Analytification.push p v = y := by
  have e : (x : origin ⟶ X).left ≫ f.left = (y : origin ⟶ U).left ≫ j.left :=
    congrArg (fun t : origin ⟶ Y => t.left) he
  let v : Points V := Over.homMk (h.lift _ _ e) (by
    rw [← Over.w i, h.lift_fst_assoc]; exact Over.w (x : origin ⟶ X))
  exact ⟨v,Over.OverMorphism.ext (h.lift_fst _ _ e),Over.OverMorphism.ext (h.lift_snd _ _ e)⟩

lemma interiorFibre {f : X ⟶ Y} {M : Model X P} {N : Model Y Q} {F : P ⟶ Q}
    (hF : Presents f M N F) (y : Points Y) (x : fibre F (N.incl y)) :
    ∃ a, M.incl a = x.val ∧ Analytification.push f a = y := by
  have he : F.map x.val = N.incl y := x.property
  have hx : x.val ∈ range M.incl := by
    rw [M.image]
    exact fun h => outside N y (he ▸ F.mapsTo h)
  obtain ⟨a,ha⟩ := hx
  exact ⟨a,ha,N.embedding.injective (by rw [← hF, ha, he])⟩

def fibreEquiv {f : X ⟶ Y} {i : V ⟶ X} {j : U ⟶ Y} {p : V ⟶ U}
    (h : IsPullback i.left p.left f.left j.left) (hi : IsOpenImmersion i.left)
    {M : Model X P} {N : Model Y Q} {F : P ⟶ Q} (hF : Presents f M N F) (y : Points U) :
    (Analytification.push p ⁻¹' {y}) ≃ fibre F (N.incl (Analytification.push j y)) := by
  let b : (Analytification.push p ⁻¹' {y}) → fibre F (N.incl (Analytification.push j y)) :=
    fun v => ⟨M.incl (Analytification.push i v.val), by
      change F.map _ = _
      rw [hF, square h, show Analytification.push p v.val = y from v.property]⟩
  apply Equiv.ofBijective b
  constructor
  · intro a c e
    apply Subtype.ext
    apply Over.OverMorphism.ext
    apply (cancel_mono i.left).mp
    exact congrArg (fun t : origin ⟶ X => t.left)
      (M.embedding.injective (congrArg Subtype.val e))
  · intro x
    obtain ⟨a,ha,he⟩ := interiorFibre hF _ x
    obtain ⟨v,hv,hp⟩ := liftPoint h a y he
    exact ⟨⟨v,hp⟩,Subtype.ext ((congrArg M.incl hv).trans ha)⟩

open ComplexPoints ComplexPoints.Holomorphic ComplexPoints.Holomorphic.Descent
open ProductOrientation ComplexOrientation

lemma changePoint {T : Type} [TopologicalSpace T] {t : T} {x y : P.space}
    (he : x = y) (j : ℕ) (u : H (localPair T t) j) (z : H P j)
    (a : localPair T t ⟶ localPair P.space x) (b : P ⟶ localPair P.space x)
    (c : localPair T t ⟶ localPair P.space y) (e : P ⟶ localPair P.space y)
    (ha : ∀ s, a.map s = c.map s) (hb : ∀ s, b.map s = e.map s)
    (h : Betti.push a j u = Betti.push b j z) : Betti.push c j u = Betti.push e j z := by
  subst y
  have ac : a = c := PairMap.ext _ _ (by ext s; exact ha s)
  have be : b = e := PairMap.ext _ _ (by ext s; exact hb s)
  rwa [← ac, ← be]

lemma sheetChart {f : X ⟶ Y} {M : Model X P} {N : Model Y Q} {F : P ⟶ Q}
    (hF : Presents f M N F) (hx : good X)
    {z : H P (2*d : ℕ)} {w : H Q (2*d : ℕ)} (hz : Positive M d z) (hw : Positive N d w)
    (a : V ⟶ X) (b : U ⟶ Y) (p : V ⟶ U) (q : U ⟶ A d)
    (ha : IsOpenImmersion a.left) (hb : IsOpenImmersion b.left)
    (hp : Etale p.left) (hq : Etale q.left) (hu : good U)
    (comm : ∀ v, Analytification.push f (Analytification.push a v) =
      Analytification.push b (Analytification.push p v))
    (v : Points V) (y : Points Y) (x : fibre F (N.incl y))
    (hv : M.incl (Analytification.push a v) = x.val) :
    Sheet F (N.incl y) x (2*d) z w (outside N y) := by
  have hv' := good_open a ha hx
  have hcomp : Etale (p ≫ q).left := by rw [Over.comp_left]; infer_instance
  obtain ⟨I,ho,ht,hg⟩ := coord_patch (p ≫ q) hv' hcomp v
  let t : I := ⟨v,ht⟩
  let k : I → Points U := fun s => Analytification.push p s.val
  let g : I → Fundamental.E d := fun s => coords d (Analytification.push q (k s))
  simp_rw [push_comp] at hg
  have hg' : IsOpenEmbedding g := hg
  let : Fact (good U) := ⟨hu⟩
  let : Fact (good V) := ⟨hv'⟩
  have hk : IsOpenEmbedding k := by
    apply ((etale_comparison p hp).1.comp ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
    intro s r e
    exact hg'.injective (congrArg (fun x => coords d (Analytification.push q x)) e)
  have h1 := normalized_of_positive M hz a (p ≫ q) ha hcomp _ ho.isOpenEmbedding_subtypeVal t
  simp_rw [push_comp] at h1
  obtain ⟨hi,_,_,u,hu1,hu2⟩ := h1 hg'
  obtain ⟨hl,_,_,u',hu3,hu4⟩ := normalized_of_positive N hw b q hb hq k hk t hg'
  have eu : u = u' := local_injective g hg' t (2*d)
    ((Relative.cls_rep hu2).symm.trans (Relative.cls_rep hu4))
  let r : I → P.space := fun s => M.incl (Analytification.push a s.val)
  let l : I → Q.space := fun s => N.incl (Analytification.push b (k s))
  have eq (s) : F.map (r s) = l s := (hF _).trans (congrArg N.incl (comm _))
  have ey : l t = N.incl y := (eq t).symm.trans ((congrArg F.map hv).trans x.property)
  let m : localPair I t ⟶ supportedPair P.space (fibre F (N.incl y)) :=
    ⟨TopCat.ofHom ⟨r,hi.continuous⟩,fun s hs he =>
      hs (hl.injective ((eq s).symm.trans (he.trans ey.symm)))⟩
  refine ⟨I,inferInstance,t,m,u,hv,?_,?_⟩
  · exact changePoint (P := P) (t := t) hv _ u z _ _ _ _ (fun _ => rfl) (fun _ => rfl) hu1
  · rw [eu]
    exact changePoint (P := Q) (t := t) ey _ u' w _ _ _ _ (fun s => (eq s).symm) (fun _ => rfl) hu3

open CategoryTheory.Limits

theorem equalOfCover (cover : denseCover) : equal := by
  intro X Y f d hx hy hp hf
  obtain ⟨n,V,U,i,j,p,hn,hi,hj,hd,hs,hpb,_,het,_,hcard⟩ := cover X Y f d hx hy hp hf
  refine ⟨n,hn,?_⟩
  intro P Q M N F hF z w hz hw
  have := M.separated
  have hu := good_open j hj hy.1
  apply byValues hy j hj hd hs N F z w
  intro y
  let E := (fibreEquiv hpb hi hF y).symm.trans (hcard y).some
  apply localDegree F _ (outside N _) E
  intro x
  obtain ⟨a,ha,he⟩ := interiorFibre hF _ x
  obtain ⟨v,hv,hp'⟩ := liftPoint hpb a y he
  obtain ⟨B,b,q,hB,hb,⟨s,hs'⟩,hq⟩ := (ComplexPoints.smoothCharts U d hu hs).2.2 y
  let W : Variety := Over.mk (pullback.fst p.left b.left ≫ V.hom)
  let r : W ⟶ V := Over.homMk (pullback.fst p.left b.left) rfl
  let l : W ⟶ B := Over.homMk (pullback.snd p.left b.left) (by
    change _ = pullback.fst p.left b.left ≫ V.hom
    rw [← Over.w p, ← Category.assoc, pullback.condition, Category.assoc, Over.w])
  have H : IsPullback r.left l.left p.left b.left := IsPullback.of_hasPullback _ _
  have hr : IsOpenImmersion r.left := by
    change IsOpenImmersion (pullback.fst p.left b.left)
    infer_instance
  have hl : Etale l.left := by
    change Etale (pullback.snd p.left b.left)
    infer_instance
  obtain ⟨t,ht,_⟩ := liftPoint H v s (hp'.trans hs'.symm)
  apply sheetChart hF hx.1 hz hw (r ≫ i) (b ≫ j) l q _ _ hl hq hB _ t
  · rw [push_comp, ht, hv, ha]
  · rw [Over.comp_left]; infer_instance
  · rw [Over.comp_left]; infer_instance
  · intro u
    rw [push_comp, square hpb, square H, push_comp]

open SchemeFoundations.Specs.IntegralCurves (genericStalkMap map_genericPoint)
open private functionField_finite_of_equal_dimension from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

lemma stalkTransport (Y : Scheme.{0}) {a b : Y} (h : a = b) :
    eqToHom (congrArg Y.presheaf.stalk h) =
    (Y.presheaf.stalkCongr (Inseparable.of_eq h)).hom := by
  subst b
  simp

lemma degreeExists {X Y : Variety} {d : ℕ} (f : X ⟶ Y)
    (hx : IntegralDim X d) (hy : IntegralDim Y d) (hp : IsProper f.left)
    (hf : Function.Surjective f.left) : ∃ n, Degree f n := by
  have := hx.2.1
  have := hy.2.1
  have := hy.1.1
  have := hy.1.2.1
  have : IsDominant f.left := ⟨hf.denseRange⟩
  let := (genericStalkMap f.left).hom.toAlgebra
  refine ⟨Module.finrank Y.left.functionField X.left.functionField,
    hx.2.1,hy.2.1,map_genericPoint f.left,?_⟩
  rw [stalkTransport _ (map_genericPoint f.left).symm]
  exact ⟨functionField_finite_of_equal_dimension Y.hom f.left (hx.2.2.trans hy.2.2.symm), rfl⟩

open private coheight_le_of_equal_dimension coheight_eq_zero_iff_generic from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

lemma genericOnly {X Y : Variety} {d : ℕ} (f : X ⟶ Y)
    [IsIntegral X.left] [IsIntegral Y.left]
    (hx : IntegralDim X d) (hy : IntegralDim Y d) (hp : IsProper f.left)
    (x : X.left) (he : f.left x = genericPoint Y.left) : x = genericPoint X.left := by
  have := hy.1.1
  have := hy.1.2.1
  have h := coheight_le_of_equal_dimension Y.hom f.left (hx.2.2.trans hy.2.2.symm) x
  rw [(coheight_eq_zero_iff_generic Y.left _).mpr he] at h
  exact (coheight_eq_zero_iff_generic X.left x).mp (le_antisymm h bot_le)

lemma finiteOpen {X Y : Variety} {d : ℕ} (f : X ⟶ Y) [IsIntegral Y.left]
    (hx : IntegralDim X d) (hy : IntegralDim Y d) (hp : IsProper f.left) :
    ∃ W : Y.left.Opens, genericPoint Y.left ∈ W ∧ IsFinite (f.left ∣_ W) := by
  have := hx.2.1
  apply exists_isFinite_morphismRestrict_of_finite_preimage_singleton
  exact (finite_singleton (genericPoint X.left)).subset fun x h => genericOnly f hx hy hp x h

open private dimensionAt_eq_zero_of_discrete from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.EtaleMorphisms
open SchemeFoundations.Specs.IntegralSchemeDimension

lemma genericSmooth {X Y : Variety} (f : X ⟶ Y) [IsIntegral X.left] [IsIntegral Y.left]
    [IsDominant f.left] [LocallyOfFinitePresentation f.left] :
    genericPoint X.left ∈ f.left.smoothLocus := by
  let := functionFieldAlgebra Y.hom
  have : CharZero Y.left.functionField := charZero_of_injective_algebraMap
    (algebraMap ℂ Y.left.functionField).injective
  have H : ∀ y : Y.left, y = genericPoint Y.left →
      ∀ φ : Y.left.presheaf.stalk y ⟶ X.left.functionField, φ.hom.EssFiniteType → φ.hom.FormallySmooth := by
    rintro _ rfl φ hft
    let := φ.hom.toAlgebra
    have : Algebra.EssFiniteType Y.left.functionField X.left.functionField := hft
    exact Algebra.FormallySmooth.of_perfectField
  exact H _ (map_genericPoint f.left) _ (LocallyOfFiniteType.stalkMap _ _)

lemma etaleOpen {X Y : Variety} {d : ℕ} (f : X ⟶ Y)
    [IsIntegral X.left] [IsIntegral Y.left] [IsDominant f.left]
    (hx : IntegralDim X d) (hy : IntegralDim Y d) (hp : IsProper f.left)
    (O : Y.left.Opens) (ho : genericPoint Y.left ∈ O) :
    ∃ W : Y.left.Opens, genericPoint Y.left ∈ W ∧ W ≤ O ∧ IsAffineOpen W ∧
      IsFinite (f.left ∣_ W) ∧ Etale (f.left ∣_ W) := by
  have := hy.1.1
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : LocallyOfFinitePresentation f.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let A := f.left.smoothLocus ⊓ f.left.quasiFiniteLocus
  let W : Y.left.Opens := O ⊓ ⟨_,(f.left.isClosedMap _ A.isOpen.isClosed_compl).isOpen_compl⟩
  have he : genericPoint Y.left ∈ W := by
    refine ⟨ho,?_⟩
    rintro ⟨x,hx',eq⟩
    apply hx'
    rw [genericOnly f hx hy hp x eq]
    refine ⟨genericSmooth f,?_⟩
    have hfin : (f.left ⁻¹' {f.left (genericPoint X.left)}).Finite := by
      rw [map_genericPoint]
      exact (finite_singleton (genericPoint X.left)).subset fun x h => genericOnly f hx hy hp x h
    have : Finite (f.left.fiber (f.left (genericPoint X.left))) :=
      (f.left.fiberHomeo _).finite_iff.mpr hfin
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  obtain ⟨D,hD,hd,hdw⟩ := exists_isAffineOpen_mem_and_subset he
  let i := (f.left ⁻¹ᵁ D).ι
  have hA (x : (f.left ⁻¹ᵁ D)) : i x ∈ A :=
    by by_contra h; exact (show i x ∈ f.left ⁻¹ᵁ W from hdw x.property).2 ⟨i x,h,rfl⟩
  have hs : Smooth (i ≫ f.left) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_le_iff.mp fun x _ => (hA x).1
  have hq : LocallyQuasiFinite (i ≫ f.left) := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
    exact top_le_iff.mp fun x _ =>
      Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.mpr (hA x).2
  have ht : Etale (i ≫ f.left) :=
    (SchemeFoundations.EtaleMorphisms.etaleIffSmoothZeroDimensionalFibers _).mpr
      ⟨hs,fun _ x => dimensionAt_eq_zero_of_discrete x⟩
  dsimp [i] at ht hq
  rw [← morphismRestrict_ι] at ht hq
  have : LocallyQuasiFinite (f.left ∣_ D) := LocallyQuasiFinite.of_comp _ D.ι
  exact ⟨D,hd,le_trans (show D ≤ W from hdw) inf_le_left,hD,IsFinite.of_isProper_of_locallyQuasiFinite _,Etale.of_comp _ D.ι⟩


open ComplexPoints.Holomorphic.Descent Fundamental.ComplexOrientation

/-- On the affine étale restriction, the generic degree equals the rank at
every prime. Base change to a complex point counts the analytic sheets. -/
theorem denseCoverThm : denseCover := by
  intro X Y f d hx hy hp hf
  obtain ⟨n,hn⟩ := degreeExists f hx hy hp hf
  have := hx.2.1
  have := hy.2.1
  have : IsDominant f.left := ⟨hf.denseRange⟩
  obtain ⟨S,b,_,hb,hne,hs,_⟩ := RegularOpen.smoothOpen Y d hy.1 hy.2.1 hy.2.2
  have ho : genericPoint Y.left ∈ b.left.opensRange :=
    (genericPoint_spec Y.left).mem_open_set_iff b.left.opensRange.isOpen |>.mpr
      ⟨b.left hne.some,trivial,hne.some,rfl⟩
  obtain ⟨W,hw,hle,ha,hfin,het⟩ := etaleOpen f hx hy hp _ ho
  let U : Variety := Over.mk (W.ι ≫ Y.hom)
  let V : Variety := Over.mk ((f.left ⁻¹ᵁ W).ι ≫ X.hom)
  let j : U ⟶ Y := Over.homMk W.ι rfl
  let i : V ⟶ X := Over.homMk (f.left ⁻¹ᵁ W).ι rfl
  let p : V ⟶ U := Over.homMk (f.left ∣_ W) (by
    change _ ≫ W.ι ≫ Y.hom = _
    rw [← Category.assoc,morphismRestrict_ι,Category.assoc,Over.w]; rfl)
  have hj : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion (f.left ⁻¹ᵁ W).ι)
  have hd : DenseRange j.left := by
    change DenseRange W.ι
    rw [DenseRange,W.range_ι]
    exact W.isOpen.dense ⟨_,hw⟩
  have hu := good_open j hj hy.1
  have hv := good_open i hi hx.1
  let : Fact (good U) := ⟨hu⟩
  let : Fact (good V) := ⟨hv⟩
  have H : IsPullback i.left p.left f.left j.left := (isPullback_morphismRestrict _ _).flip
  refine ⟨n,V,U,i,j,p,hn,hi,hj,hd,?_,H,hfin,het,(etale_comparison p het).1,?_⟩
  swap
  · obtain ⟨hX,hY,hgen,hdeg⟩ := hn
    exact BettiEtaleCount.count p hv hu ha hfin het
      (BettiEtaleRank.genericRank (f := f) (n := n) i j p hgen hdeg hi hj hd H ha hfin het)
  have hr : range j.left.base ⊆ range b.left.base := by
    change range W.ι.base ⊆ _
    rw [W.range_ι]
    exact hle
  let l := IsOpenImmersion.lift b.left j.left hr
  have hl : l ≫ b.left = j.left := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion l := by unfold l; infer_instance
  rw [← Over.w j, ← hl, Category.assoc, Over.w]
  exact Nat.zero_add d ▸ (inferInstance : SmoothOfRelativeDimension (0+d) (l ≫ S.hom))

theorem equalThm : equal := equalOfCover denseCoverThm

open Specs.SchemeFoundations.ClassicalProjectiveMorphisms
open P202Specs.RelativeFundamentalClass

abbrev absolute (X : Variety) := boundaryPair (Points X) ∅

def absoluteMap (f : X ⟶ Y) : absolute X ⟶ absolute Y :=
  ⟨TopCat.ofHom ⟨_,ComplexPoints.continuousMaps f⟩, fun _ h => h⟩

/-- A projective support admits its own complex point space with empty boundary
as a finite pair. Its orientation can therefore be pushed by the actual map. -/
lemma projectiveModel (h : ClassicallyProjective X.hom) :
    ∃ M : Model X (absolute X), ∀ x, M.incl x = x := by
  have hc := ComplexPoints.compactProjective X h
  obtain ⟨n,k,hk,hw⟩ := h
  let i : X ⟶ projectiveSpace base n := Over.homMk k hw
  have : IsClosedImmersion i.left := hk
  obtain ⟨M,_⟩ := realizationThm X n i inferInstance (range i.left.base) ∅
    i.left.isClosedEmbedding.isClosed_range isClosed_empty (by simp)
  have hs : Function.Surjective M.incl := by
    intro x
    change x ∈ range M.incl
    rw [M.image]
    exact fun h => h
  let e := IsHomeomorph.homeomorph M.incl
    ⟨M.embedding.continuous,M.embedding.isOpenMap, M.embedding.injective,hs⟩
  have := M.separated
  refine ⟨⟨hc,M.embedding.toIsEmbedding.t2Space,?_,id,(Homeomorph.refl (Points X)).isOpenEmbedding,by
    change range (@id (Points X)) = (∅ : Set (Points X))ᶜ
    simp⟩,fun _ => rfl⟩
  obtain ⟨m,K,A,u,hu⟩ := M.finite
  refine ⟨m,K,A,e.trans u,?_⟩
  ext x
  exact Set.ext_iff.mp hu (e x)

open private pointDim_map_le pointDim_generic from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

lemma imageDimension {e : ℕ} (f : X ⟶ Y) (hx : IntegralDim X d) (hy : IntegralDim Y e)
    (hp : IsProper f.left) (hf : Function.Surjective f.left) : e ≤ d := by
  have := hx.2.1
  have := hy.2.1
  have := hy.1.1
  have := hy.1.2.1
  have : IsDominant f.left := ⟨hf.denseRange⟩
  have h := pointDim_map_le Y.hom f.left (genericPoint X.left)
  rw [map_genericPoint,pointDim_generic,pointDim_generic,hy.2.2,hx.2.2] at h
  exact_mod_cast h

/-- Apply the calculation on the integral image and then map into the ambient
space. Both orientations and the map of pairs are supplied in this formula. -/
theorem projectivePush {T : Variety} {e : ℕ} (f : X ⟶ Y) (k : Y ⟶ T)
    (hx : IntegralDim X d) (hy : IntegralDim Y e)
    (hX : ClassicallyProjective X.hom) (hY : ClassicallyProjective Y.hom)
    (hp : IsProper f.left) (hf : Function.Surjective f.left) :
    ∃ (M : Model X (absolute X)) (N : Model Y (absolute Y)) (z : H (absolute X) (2*d : ℕ)),
      (∀ x, M.incl x = x) ∧ (∀ y, N.incl y = y) ∧ Positive M d z ∧
      ((e < d ∧ Betti.push (absoluteMap (f ≫ k)) (2*d : ℕ) z = 0) ∨
        (e = d ∧ ∃ n w, Degree f n ∧ Positive N d w ∧
          Betti.push (absoluteMap (f ≫ k)) (2*d : ℕ) z =
            (n : ℚ) • Betti.push (absoluteMap k) (2*d : ℕ) w)) := by
  obtain ⟨M,hm⟩ := projectiveModel hX
  obtain ⟨N,hn⟩ := projectiveModel hY
  obtain ⟨z,hz⟩ := (integralThm X _ M d hx).exists
  have hF : Presents f M N (absoluteMap f) := by
    intro x
    rw [hm,hn]
    rfl
  have hc : absoluteMap (f ≫ k) = absoluteMap f ≫ absoluteMap k :=
    PairMap.ext _ _ (by ext x; exact ComplexPoints.push_comp f k x)
  refine ⟨M,N,z,hm,hn,hz,?_⟩
  rw [hc,← composite]
  rcases (imageDimension f hx hy hp hf).lt_or_eq with he|he
  · exact Or.inl ⟨he,by rw [dropThm X Y f d e hx hy hp hf he _ _ M N _ hF z hz,map_zero]⟩
  · subst e
    obtain ⟨w,hw⟩ := (integralThm Y _ N d hy).exists
    obtain ⟨n,hdeg,hpush⟩ := equalThm X Y f d hx hy hp hf
    exact Or.inr ⟨rfl,n,w,hdeg,hw,by rw [hpush _ _ M N _ hF z w hz hw,map_smul]⟩

end GeoVolumeTwo.Betti.ProperPush
