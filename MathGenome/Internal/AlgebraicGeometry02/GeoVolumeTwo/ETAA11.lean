import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA11
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSectionComponents
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.MvPolynomial.Funext

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat
open GeoVolumeTwo.EtaSectionComponents
universe u
noncomputable section
namespace GeoVolumeTwo.ETAA11
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {X S Y T : Scheme.{u}}

variable {K R : Type u} [Field K] [CommRing R]

/-- Roots of unity at which the derivative of some defining equation
`X ^ n - 1` is nonzero. These give coordinates that lift over arbitrary bases. -/
def simpleRoots (K : Type u) [Field K] : Set K :=
  {z | ∃ n : ℕ, (n : K) ≠ 0 ∧ z ≠ 0 ∧ z ^ n = 1}

lemma infiniteRoots [IsSepClosed K] : (simpleRoots K).Infinite := by
  intro h
  obtain ⟨m, hm⟩ := (h.image orderOf).bddAbove
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, m < n ∧ (n : K) ≠ 0 := by
    by_cases e : ((m+1 : ℕ) : K) = 0
    · exact ⟨m+1+1, by omega, by rw [Nat.cast_add, e, zero_add, Nat.cast_one]; exact one_ne_zero⟩
    · exact ⟨m+1, by omega, e⟩
  have : NeZero (n : K) := ⟨hn'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  exact hn.not_ge (hz.eq_orderOf ▸ hm (Set.mem_image_of_mem orderOf
    (show z ∈ simpleRoots K from ⟨n, hn', hz.ne_zero (by omega), hz.pow_eq_one⟩)))

open Polynomial in
lemma adjoinRoot (a : R →+* K) (z : K) (hz : z ∈ simpleRoots K) :
    ∃ (D : Type u) (_ : CommRing D) (b : R →+* D) (c : D →+* K),
      b.Etale ∧ c.comp b = a ∧ z ∈ Set.range c := by
  obtain ⟨n, hn, hz, he⟩ := hz
  have hn' : n ≠ 0 := by intro e; simp [e] at hn
  let := a.toAlgebra
  let p : Polynomial R := Polynomial.X ^ n - C 1
  let P : StandardEtalePair R := ⟨p, monic_X_pow_sub_C _ hn', derivative p,
    1, 0, 1, by simp⟩
  have h : P.HasMap z := by
    constructor
    · simp [P, p, he]
    · simp [P, p, derivative_X_pow, hn, hz]
  exact ⟨P.Ring, inferInstance, algebraMap R P.Ring, (P.lift z h).toRingHom,
    RingHom.etale_algebraMap.mpr inferInstance, RingHom.ext (P.lift z h).commutes,
    P.X, P.lift_X z h⟩

lemma adjoinMany {ι : Type} (a : R →+* K) (z : ι → K)
    (hz : ∀ i, z i ∈ simpleRoots K) (s : Finset ι) :
    ∃ (D : Type u) (_ : CommRing D) (b : R →+* D) (c : D →+* K),
      b.Etale ∧ c.comp b = a ∧ ∀ i ∈ s, z i ∈ Set.range c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨R, inferInstance, RingHom.id _, a, RingHom.Etale.containsIdentities _, rfl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨D, _, b, c, hb, e, h⟩ := ih
    obtain ⟨E, _, d, f, hd, w, t⟩ := adjoinRoot c _ (hz i)
    refine ⟨E, inferInstance, d.comp b, f, RingHom.Etale.stableUnderComposition b d hb hd,
      by rw [← RingHom.comp_assoc, w, e], ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact t
    obtain ⟨x, hx⟩ := h j hj
    exact ⟨d x, (DFunLike.congr_fun w x).trans hx⟩

open MvPolynomial in
/-- Any nonempty open of affine space over K meets a slice defined over
an étale R-algebra. Choose the coordinates in the infinite set of simple
roots and adjoin them successively, inverting the corresponding derivatives. -/
lemma denseSlices [IsSepClosed K] (a : R →+* K) {n : ℕ}
    {W : Set (Spec (.of (MvPolynomial (Fin n) K)))} (hw : IsOpen W) (hne : W.Nonempty) :
    ∃ (D : Scheme.{u}) (_ : IsAffine D) (j : D ⟶ Spec (.of (MvPolynomial (Fin n) R))),
      Etale (j ≫ Spec.map (ofHom C)) ∧
      ∃ y ∈ W, Spec.map (ofHom (MvPolynomial.map a)) y ∈ Set.range j := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens
    (R := MvPolynomial (Fin n) K)).isOpen_iff.mp hw x hx
  have h : ∃ z : Fin n → K, (∀ i, z i ∈ simpleRoots K) ∧ eval z p ≠ 0 := by
    by_contra! h
    have e : p = 0 := funext_set (fun _ => simpleRoots K) (fun _ => infiniteRoots)
      (fun z hz => by rw [map_zero]; exact h z fun i => hz i trivial)
    exact hp (e.symm ▸ Ideal.zero_mem _)
  obtain ⟨z, hz, hp'⟩ := h
  obtain ⟨D, _, b, c, hb, w, hc⟩ := adjoinMany a z hz Finset.univ
  choose t ht using fun i => hc i (Finset.mem_univ i)
  let j := eval₂Hom b t
  have e : j.comp C = b := RingHom.ext fun _ => eval₂Hom_C ..
  have e' : c.comp j = (eval z).comp (MvPolynomial.map a) := by
    ext
    · simp [j, ← w]
    · simp [j, ht]
  let k := IsLocalRing.closedPoint K
  refine ⟨_, inferInstance, Spec.map (ofHom j), ?_, Spec.map (ofHom (eval z)) k, hsub ?_,
    Spec.map (ofHom c) k, ?_⟩
  · rw [← Spec.map_comp, ← ofHom_comp, e]
    exact HasRingHomProperty.Spec_iff.mpr hb
  · change eval z p ∉ (IsLocalRing.closedPoint K).asIdeal
    intro h
    change eval z p ∈ IsLocalRing.maximalIdeal K at h
    rw [IsLocalRing.maximalIdeal_eq_bot] at h
    exact hp' h
  · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Spec.map_comp,
      ← Spec.map_comp, ← ofHom_comp, ← ofHom_comp, e']

abbrev proj (R : Type u) [CommRing R] (n : ℕ) :=
  Spec.map (ofHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R))

attribute [local instance] MvPolynomial.algebraMvPolynomial
lemma slice [IsSepClosed K] {n : ℕ} (h : X ⟶ Spec (.of (MvPolynomial (Fin n) R)))
    [Etale h] {f : X ⟶ Spec (.of R)} (hf : h ≫ proj R n = f)
    {g : Spec (.of K) ⟶ Spec (.of R)} {p : Y ⟶ X} {q : Y ⟶ Spec (.of K)}
    (hy : IsPullback p q f g) {W : Set Y} (hw : IsOpen W) (hne : W.Nonempty) :
    ∃ (D : Scheme.{u}) (_ : IsAffine D) (j : D ⟶ Spec (.of (MvPolynomial (Fin n) R))),
      Etale (j ≫ proj R n) ∧ ∃ y ∈ W, h (p y) ∈ Set.range j := by
  subst f
  obtain ⟨a, rfl⟩ := Spec.map_surjective g
  let b : R →+* K := a.hom
  let := b.toAlgebra
  let m := Spec.map (ofHom (MvPolynomial.map (σ := Fin n) b))
  have H : IsPullback m (proj K n) (proj R n) (Spec.map a) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_of_isPushout R
      (MvPolynomial (Fin n) R) K (MvPolynomial (Fin n) K))
  let l := H.lift (p ≫ h) q (by rw [Category.assoc, hy.w])
  have e : l ≫ m = p ≫ h := H.lift_fst ..
  have hl : IsPullback p l h m := IsPullback.of_bot
    (by rw [show l ≫ proj K n = q from H.lift_snd ..]; exact hy) e.symm H
  have : Etale l := MorphismProperty.of_isPullback hl (inferInstance : Etale h)
  obtain ⟨D, hd, j, hj, _, ⟨y, hy', rfl⟩, hm⟩ := denseSlices b (l.isOpenMap W hw) (hne.image l)
  exact ⟨D, hd, j, hj, y, hy', by rw [← Scheme.Hom.comp_apply, ← e]; exact hm⟩

/-- After field base change, a nonempty open inside the section component
embeds openly into an integral scheme by `fieldData`. -/
lemma connectedOpen {f : X ⟶ S} [Smooth f] [IsAffineHom f]
    {s : S ⟶ X} (hs : s ≫ f = 𝟙 _) (U : X.Opens)
    (hu : (U : Set X) ⊆ sectionComponents f s)
    {g : Spec (.of K) ⟶ S} {p : Y ⟶ U.toScheme} {q : Y ⟶ Spec (.of K)}
    (h : IsPullback p q (U.ι ≫ f) g) [Nonempty Y] : ConnectedSpace Y := by
  obtain ⟨V, hV, _, hi⟩ := fieldData hs (.of_hasPullback f g)
  let W := pullback.fst f g ⁻¹ᵁ U
  have hw : W ≤ V := by
    change (W : Set ↥(pullback f g)) ⊆ (V : Set ↥(pullback f g))
    rw [hV]
    exact Set.preimage_mono hu
  let e := h.isoPullback ≪≫ ((isPullback_morphismRestrict (pullback.fst f g) U).paste_vert
    (IsPullback.of_hasPullback f g)).isoPullback.symm
  have : PreirreducibleSpace Y := (e.hom ≫ Scheme.homOfLE _ hw).isOpenEmbedding.preirreducibleSpace
  have : IrreducibleSpace Y := ⟨inferInstance⟩
  infer_instance

def Chart (f : X ⟶ S) (x : X) : Prop :=
  ∃ (U V : Scheme.{u}) (_ : IsAffine U) (_ : IsAffine V)
    (p : U ⟶ X) (q : U ⟶ V) (g : V ⟶ S) (s : V ⟶ U),
    Etale p ∧ Etale g ∧ p ≫ f = q ≫ g ∧ Smooth q ∧
    s ≫ q = 𝟙 V ∧ GeometricallyConnected q ∧ x ∈ Set.range p

lemma Chart.compose {f : X ⟶ S} {g : Y ⟶ T} {y : Y} (c : Chart g y)
    (a : Y ⟶ X) (b : T ⟶ S) [Etale a] [Etale b] (h : a ≫ f = g ≫ b) :
    Chart f (a y) := by
  obtain ⟨U, V, hu, hv, p, q, r, s, _, _, w, hq, hs, hc, z, rfl⟩ := c
  exact ⟨U, V, hu, hv, p ≫ a, q, r ≫ b, s, inferInstance, inferInstance,
    by rw [Category.assoc, h, ← Category.assoc, w, Category.assoc], hq, hs, hc, z, rfl⟩

lemma shrinkChart [IsAffine X] [IsAffine S] {f : X ⟶ S} [Smooth f]
    {s : S ⟶ X} (hs : s ≫ f = 𝟙 _) {x : X} (hx : x ∈ sectionComponents f s) :
    Chart f x := by
  obtain ⟨W, hw, _, _⟩ := components f s hs
  have ho : IsOpen (sectionComponents f s) := hw ▸ W.isOpen
  obtain ⟨U, hu, hx', hy, hu'⟩ := affinePair ho hx (section_mem hs (f x))
  have : IsAffine U.toScheme := hu
  obtain ⟨V, hv, hz, _, hv'⟩ := affinePair ((U.isOpen).preimage s.continuous)
    (show f x ∈ s ⁻¹' (U : Set X) from hy) hy
  let r := U.ι ≫ f
  have ht : s.resLE U V hv' ≫ r = 𝟙 _ ≫ V.ι := by
    unfold r
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, hs, Category.comp_id, Category.id_comp]
  have H := (isPullback_morphismRestrict r V).flip
  let t := H.lift _ _ ht
  have he : t ≫ (r ∣_ V) = 𝟙 _ := H.lift_snd ..
  refine ⟨_, _, hv.preimage r, hv, (r ⁻¹ᵁ V).ι ≫ U.ι, r ∣_ V, V.ι, t, inferInstance,
    inferInstance, by rw [Category.assoc]; exact H.w, inferInstance, he, ?_, ⟨⟨x, hx'⟩, hz⟩, rfl⟩
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ g => ?_⟩
  have : Nonempty ↥(pullback (r ∣_ V) g) :=
    ⟨liftSec he g (IsLocalRing.closedPoint K)⟩
  exact connectedOpen hs U hu' ((IsPullback.of_hasPullback _ g).paste_horiz H)

/-- Pull back the diagonal section along a multisection through the second
projection of z. The first projection then lies in the required chart. -/
lemma chartFromSlice [IsAffine X] [IsAffine S] [IsAffine T]
    (f : X ⟶ S) [Smooth f] (a : T ⟶ X) [Etale (a ≫ f)]
    {z : ↥(pullback f f)} (hz : z ∈ sectionComponents (pullback.snd f f) (pullback.diagonal f))
    (ha : pullback.snd f f z ∈ Set.range a) : Chart f (pullback.fst f f z) := by
  let p := pullback.fst (pullback.snd f f) a
  let q := pullback.snd (pullback.snd f f) a
  have H : IsPullback p q (pullback.snd f f) a := .of_hasPullback ..
  have H' := H.paste_horiz (.of_hasPullback f f)
  have : Etale (p ≫ pullback.fst f f) :=
    MorphismProperty.of_isPullback H'.flip (inferInstance : Etale (a ≫ f))
  let t := liftSec (pullback.diagonal_snd f) a
  have ht : t ≫ q = 𝟙 _ := pullback.lift_snd ..
  obtain ⟨y, hy⟩ := ha
  obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback H z y hy.symm
  have hm : v ∈ sectionComponents q t := by
    rw [← base_change (pullback.diagonal_snd f) H ht (pullback.lift_fst ..),
      Set.mem_preimage, hv]
    exact hz
  rw [← hv]
  exact (shrinkChart ht hm).compose _ _ H'.w

lemma sliceChart [IsAffine X] [IsAffine S] (f : X ⟶ S) [Smooth f]
    (h : X ⟶ Y) [Etale h] (r : Y ⟶ S) (hf : h ≫ r = f)
    {z : ↥(pullback f f)} (hz : z ∈ sectionComponents (pullback.snd f f) (pullback.diagonal f))
    [IsAffine Y] [IsAffine T] (j : T ⟶ Y) [Etale (j ≫ r)]
    (hj : h (pullback.snd f f z) ∈ Set.range j) : Chart f (pullback.fst f f z) := by
  have : Etale (pullback.fst h j ≫ f) := by
    rw [← hf, ← Category.assoc, pullback.condition, Category.assoc]
    infer_instance
  obtain ⟨y, hy⟩ := hj
  obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback (.of_hasPullback h j) _ _ hy.symm
  exact chartFromSlice f (pullback.fst h j) hz ⟨v, hv⟩

/-- Fix the first coordinate at a geometric lift of x. Vary the second in
the open union of components through the diagonal, and use étale coordinates
to find an étale multisection meeting this open. -/
lemma affineChart [IsAffine X] {n : ℕ} (f : X ⟶ Spec (.of R)) [Smooth f]
    (h : X ⟶ Spec (.of (MvPolynomial (Fin n) R))) [Etale h]
    (hf : h ≫ proj R n = f) (x : X) : Chart f x := by
  let L := SeparableClosure (X.residueField x)
  let a := π (X.residueField x) L ≫ X.fromSpecResidueField x
  let g := a ≫ f
  let p := pullback.fst f g
  let q := pullback.snd f g
  have H : IsPullback p q f g := .of_hasPullback ..
  let d := pullback.lift (q ≫ a) p (by rw [Category.assoc]; exact H.w.symm :
    (q ≫ a) ≫ f = p ≫ f)
  have e₁ : d ≫ pullback.fst f f = q ≫ a := pullback.lift_fst ..
  have e₂ : d ≫ pullback.snd f f = p := pullback.lift_snd ..
  let b := pullback.lift a (𝟙 _) (by rw [Category.id_comp] : a ≫ f = 𝟙 _ ≫ g)
  have eb : b ≫ d = a ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · rw [Category.assoc, e₁, ← Category.assoc, show b ≫ q = 𝟙 _ from pullback.lift_snd ..]
      simp
    · rw [Category.assoc, e₂, show b ≫ p = a from pullback.lift_fst ..]
      simp
  obtain ⟨W, hw, _, _⟩ := components _ _ (pullback.diagonal_snd f)
  have hn : (d ⁻¹' (W : Set ↥(pullback f f))).Nonempty := by
    refine ⟨b (IsLocalRing.closedPoint L), ?_⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, eb, hw]
    exact section_mem (pullback.diagonal_snd f) _
  obtain ⟨D, hd, j, hj, y, hy, hy'⟩ := slice (K := L) h hf H (W.isOpen.preimage d.continuous) hn
  rw [Set.mem_preimage, hw] at hy
  rw [← e₂, Scheme.Hom.comp_apply] at hy'
  have hc := sliceChart f h _ hf hy j hy'
  rw [← Scheme.Hom.comp_apply, e₁] at hc
  have eq : (q ≫ a) y = x := Scheme.fromSpecResidueField_apply x _
  rw [eq] at hc
  exact hc

theorem charts : Specs.GeoVolumeTwo.ETAA11.charts.{u} := by
  intro X S f hf x
  obtain ⟨V, hv, U, hu, hx, i, n, b, hb, he⟩ := (Local.etaleCoordinates f).mp hf x
  obtain ⟨y, hy⟩ := hu.range_fromSpec.ge hx
  let h := Spec.map (ofHom b)
  have : Etale h := HasRingHomProperty.Spec_iff.mpr he
  have : Smooth (proj Γ(S, V) n) := specSmooth
  have e : h ≫ proj Γ(S, V) n = Spec.map (f.appLE V U i) := by
    unfold h proj
    rw [← Spec.map_comp, ← ofHom_comp, hb]
    rfl
  rw [← hy]
  exact (affineChart _ h rfl y).compose hu.fromSpec hv.fromSpec
    (by rw [e]; exact (IsAffineOpen.SpecMap_appLE_fromSpec f hv hu i).symm)

end GeoVolumeTwo.ETAA11
