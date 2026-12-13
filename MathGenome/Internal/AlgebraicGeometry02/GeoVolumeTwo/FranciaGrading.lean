import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FranciaGrading
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Veronese
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry MvPolynomial DirectSum SetLike
open scoped DirectSum
open Specs.GeoVolumeTwo.Veronese Specs.GeoVolumeTwo.FranciaGrading
universe u
noncomputable section
namespace GeoVolumeTwo.FranciaGrading
variable (k : Type u) [Field k]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

private lemma hx (i : Fin 2) : IsWeightedHomogeneous w (x k i) 1 := by
  have h : w (i.castLE (by decide : 2 ≤ 4)) = 1 := by fin_cases i <;> rfl
  exact h ▸ isWeightedHomogeneous_X (R := k) w _
private lemma hy : IsWeightedHomogeneous w (y k) (-1) :=
  isWeightedHomogeneous_X k w 2
private lemma hz : IsWeightedHomogeneous w (z k) (-2) :=
  isWeightedHomogeneous_X k w 3

private lemma inv_le : invariants k ⊆ A k := by
  rintro f (⟨i,rfl⟩|⟨⟨i,j⟩,rfl⟩)
  · exact (hx k i).mul (hy k)
  · exact ((hx k i).mul (hx k j)).mul (hz k)

private lemma pair (T : Subring (R k)) (hi : invariants k ⊆ T)
    (l : List (Fin 2)) (c d : ℕ)
    (hp : c + 2*d < l.length → ∀ i, x k i ∈ T)
    (hn : l.length < c + 2*d → y k ∈ T ∧ z k ∈ T ∧ ∀ i, x k i * z k ∈ T) :
    (l.map (x k)).prod * y k ^ c * z k ^ d ∈ T := by
  match l, c, d with
  | [], 0, 0 => simp
  | [], c+1, d | [], 0, d+1 =>
    obtain ⟨b,e,_⟩ := hn (by simp)
    exact T.mul_mem (T.mul_mem (by simp) (T.pow_mem b _)) (T.pow_mem e _)
  | i::l, 0, 0 =>
    simp only [pow_zero, mul_one]
    exact T.list_prod_mem (fun f hf => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      exact hp (by simp) j)
  | i::l, c+1, d =>
    have ih := pair T hi l c d (fun h => hp (by simp; omega)) (fun h => hn (by simp; omega))
    have h : x k i * y k ∈ T := hi (Or.inl ⟨i,rfl⟩)
    simp only [List.map_cons, List.prod_cons, pow_succ]
    convert T.mul_mem h ih using 1
    ac_rfl
  | [i], 0, d+1 =>
    obtain ⟨_,e,a⟩ := hn (by simp; omega)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_zero,
      mul_one, pow_succ]
    convert T.mul_mem (a i) (T.pow_mem e d) using 1
    ac_rfl
  | i::j::l, 0, d+1 =>
    have ih := pair T hi l 0 d (fun h => hp (by simp; omega)) (fun h => hn (by simp; omega))
    have h : x k i * x k j * z k ∈ T := hi (Or.inr ⟨(i,j),rfl⟩)
    simp only [List.map_cons, List.prod_cons, pow_succ]
    convert T.mul_mem h ih using 1
    ac_rfl
termination_by l.length

private lemma generate (T : Subring (R k)) (hc : ∀ a : k, C a ∈ T)
    (hi : invariants k ⊆ T) {m : ℤ} (f : R k) (hf : IsWeightedHomogeneous w f m)
    (hp : 0 < m → ∀ i, x k i ∈ T)
    (hn : m < 0 → y k ∈ T ∧ z k ∈ T ∧ ∀ i, x k i * z k ∈ T) : f ∈ T := by
  rw [as_sum f]
  apply T.sum_mem
  intro p h
  have e := hf (mem_support_iff.mp h)
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_four] at e
  simp [w] at e
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]
  apply T.mul_mem (hc _)
  have ht := pair k T hi (List.replicate (p 0) 0 ++ List.replicate (p 1) 1)
    (p 2) (p 3) (fun h => hp (by simp at h; omega)) (fun h => hn (by simp at h; omega))
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate] at ht
  exact ht

private lemma invariant_generation : A k = Algebra.adjoin k (invariants k) := by
  refine le_antisymm ?_ (Algebra.adjoin_le (inv_le k))
  intro f hf
  exact generate k (Algebra.adjoin k (invariants k)).toSubring
    (fun a => (Algebra.adjoin k (invariants k)).algebraMap_mem a)
    Algebra.subset_adjoin (m := 0) f hf (by simp) (by simp)

private lemma normal : IsIntegrallyClosed (A k) := by
  let F := FractionRing (R k)
  have inj : Function.Injective (algebraMap (A k) F) :=
    (IsFractionRing.injective (R k) F).comp Subtype.val_injective
  let φ : FractionRing (A k) →ₐ[A k] F :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId (A k) F) inj
  apply (isIntegrallyClosed_iff (FractionRing (A k))).mpr
  intro t ht
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (R := R k) (K := F) (ht.map φ).tower_top
  obtain ⟨⟨a,b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (A k)) t
  have he := congrArg φ h
  simp only [map_mul, φ.commutes, ← hp] at he
  have he' : p * b.val.val = a.val := IsFractionRing.injective (R k) F (by
    rw [map_mul]; exact he)
  let W := weightedHomogeneousSubmodule k w
  have hh : (decompose W p 0 : R k) * b.val.val = a.val := by
    rw [← coe_decompose_mul_of_right_mem_zero W (show b.val.val ∈ W 0 from b.val.property),
      he', decompose_of_mem_same W (show a.val ∈ W 0 from a.property)]
  have hb : b.val.val ≠ 0 := fun h0 => nonZeroDivisors.ne_zero b.property (Subtype.ext h0)
  have eq := mul_right_cancel₀ hb (hh.trans he'.symm)
  have hm : p ∈ W 0 := eq ▸ (decompose W p 0).property
  exact ⟨⟨p,hm⟩, φ.injective ((φ.commutes ⟨p,hm⟩).trans hp)⟩

private lemma side_exists (s : Bool) : Nonempty (Side k s) := by
  let W := weightedHomogeneousSubmodule k w
  let B := Subring.closure {f : R k | ∃ n, f ∈ W (degree s n)}
  have inc : ∀ n, ∀ f ∈ W (degree s n), f ∈ B :=
    fun n f h => Subring.subset_closure (show ∃ m, f ∈ W (degree s m) from ⟨n,h⟩)
  let G := Specs.GeoVolumeTwo.FranciaGrading.piece k s B
  let gm : GradedMonoid G := {
    one_mem := show (1 : R k) ∈ W (degree s 0) by simpa [degree] using one_mem_graded W
    mul_mem := by
      intro i j a b ha hb
      change a.val * b.val ∈ W (degree s (i+j))
      rw [show degree s (i+j) = degree s i + degree s j by cases s <;> simp [degree, add_comm]]
      exact mul_mem_graded (show a.val ∈ W (degree s i) from ha)
        (show b.val ∈ W (degree s j) from hb) }
  suffices h : IsInternal G from ⟨B,inc,{ toGradedMonoid := gm, toDecomposition := h.chooseDecomposition }⟩
  have extract (t : ⨁ n, G n) (i : ℕ) :
      (decompose W ((DirectSum.coeAddMonoidHom G t : B) : R k) (degree s i) : R k) = (t i).val.val := by
    induction t using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [decompose_add, ha, hb]
    | of j f =>
      rw [coeAddMonoidHom_of]
      have hf : f.val.val ∈ W (degree s j) := f.property
      by_cases e : i = j
      · subst i; rw [of_eq_same, decompose_of_mem_same W hf]
      · rw [of_eq_of_ne _ _ _ e, decompose_of_mem_ne W hf (by cases s <;> simp [degree,Ne.symm e])]
        rfl
  constructor
  · intro a b e
    apply DFinsupp.ext; intro i; apply Subtype.ext; apply Subtype.ext
    exact (extract a i).symm.trans (by rw [e,extract])
  · let q := B.subtype.comp (coeRingHom G)
    have hr : B ≤ q.range := by
      apply Subring.closure_le.mpr
      rintro f ⟨i,hi⟩
      refine ⟨of (fun n => G n) i ⟨⟨f,inc i f hi⟩,hi⟩, ?_⟩
      simp [q]
    intro a
    obtain ⟨b,hb⟩ := hr a.property
    exact ⟨b,Subtype.ext hb⟩

variable {k} {s : Bool}

private lemma mem_zero (_S : Side k s) (f : R k) (h : f ∈ A k) :
    IsWeightedHomogeneous w f (degree s 0) := by
  simpa [degree] using (show IsWeightedHomogeneous w f 0 from h)

private lemma base (S : Side k s) : S.base := by
  let b : S.gr 0 →+* A k := {
    toFun := fun f => ⟨f.val.val, by
      have h : IsWeightedHomogeneous w f.val.val (degree s 0) := f.property
      change IsWeightedHomogeneous w f.val.val 0
      simpa [degree] using h⟩
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_one' := rfl }
  have hb : Function.Bijective b := by
    constructor
    · exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun t : A k => t.val) h))
    · intro f
      have h := mem_zero S f.val f.property
      exact ⟨⟨⟨_,S.contains 0 _ h⟩,h⟩,rfl⟩
  exact ⟨RingEquiv.ofBijective b hb, fun _ => rfl⟩

private lemma adjoin_top (S : Side k s) (E : Set S.ring)
    (hp : s = false → ∀ i, x k i ∈ S.ring.subtype '' E)
    (hn : s = true → y k ∈ S.ring.subtype '' E ∧ z k ∈ S.ring.subtype '' E ∧
      ∀ i, x k i * z k ∈ S.ring.subtype '' E) :
    Algebra.adjoin (S.gr 0) E = ⊤ := by
  classical
  let U := Algebra.adjoin (S.gr 0) E
  let T := U.toSubring.map S.ring.subtype
  have ha : (A k : Set (R k)) ⊆ T := by
    intro f hf
    have h := mem_zero S f hf
    exact ⟨_,U.algebraMap_mem ⟨⟨_,S.contains 0 _ h⟩,h⟩,rfl⟩
  have he : S.ring.subtype '' E ⊆ T := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,Algebra.subset_adjoin hf,rfl⟩
  apply top_unique
  intro f _
  rw [← sum_support_decompose S.gr f]
  apply sum_mem
  intro n _
  let g := decompose S.gr f n
  have h := generate k T (fun a => ha ((A k).algebraMap_mem a)) (Set.Subset.trans (inv_le k) ha)
    (m := degree s n) g.val.val g.property
    (fun h i => he (hp (by cases s <;> simp [degree] at h ⊢; omega) i))
    (fun h => by
      obtain ⟨b,c,a⟩ := hn (by cases s <;> simp [degree] at h ⊢; omega)
      exact ⟨he b, he c, fun i => he (a i)⟩)
  obtain ⟨u,hu,eq⟩ := h
  exact (show u = g.val from Subtype.ext eq) ▸ (show u ∈ U from hu)

section
variable {B : Type u} [CommRing B] (G : ℕ → AddSubgroup B) [GradedRing G]

private lemma standard_two (E : Set B) (hg : Algebra.adjoin (G 0) E = ⊤)
    (hd : ∀ f ∈ E, f ∈ G 1 ∨ f ∈ G 2) : Standard G 2 := by
  let T := Algebra.adjoin (G 0) (G 2 : Set B)
  have aux (f : B) (h : f ∈ Submonoid.closure E) :
      ∃ n, f ∈ G n ∧ (n % 2 = 0 → f ∈ T) ∧
        (n % 2 = 1 → ∀ t ∈ G 1, t*f ∈ T) := by
    induction h using Submonoid.closure_induction_left with
    | one => exact ⟨0,one_mem_graded G,fun _ => one_mem _,by simp⟩
    | mul_left a ha b _ ih =>
      obtain ⟨m,hb,he,ho⟩ := ih
      rcases hd a ha with h|h
      · refine ⟨1+m,mul_mem_graded h hb,fun e => ho (by omega) a h,?_⟩
        intro e t ht
        rw [← mul_assoc]
        exact T.mul_mem (Algebra.subset_adjoin (mul_mem_graded ht h)) (he (by omega))
      · refine ⟨2+m,mul_mem_graded h hb,fun e =>
          T.mul_mem (Algebra.subset_adjoin h) (he (by omega)),?_⟩
        intro e t ht
        rw [mul_left_comm]
        exact T.mul_mem (Algebra.subset_adjoin h) (ho (by omega) t ht)
  intro n f hf
  have h : f ∈ Submodule.span (G 0) (Submonoid.closure E : Set B) := by
    rw [← Algebra.adjoin_eq_span, hg]; trivial
  suffices (decompose G f (2*n) : B) ∈ T by
    rwa [decompose_of_mem_same G hf] at this
  clear hf
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m,hm,he,_⟩ := aux a ha
    by_cases e : m = 2*n
    · subst m; rw [decompose_of_mem_same G hm]; exact he (by omega)
    · rw [decompose_of_mem_ne G hm e]; exact zero_mem _
  | zero => simp
  | add a b _ _ ha hb =>
    rw [decompose_add, DFinsupp.add_apply, AddSubgroup.coe_add]
    exact add_mem ha hb
  | smul a b _ ih =>
    change (decompose G (a.val * b) (2*n) : B) ∈ T
    rw [coe_decompose_mul_of_left_mem_zero G a.property]
    exact T.mul_mem (T.algebraMap_mem a) ih

private lemma finite_gen (E : Set B) (he : E.Finite) (h : Algebra.adjoin (G 0) E = ⊤) :
    Algebra.FiniteType (G 0) B := by
  classical
  exact ⟨he.toFinset,by simpa using h⟩
end

private lemma plus (S : Side k false) :
    positive S ∧ Standard S.gr 2 ∧ Algebra.FiniteType (S.gr 0) S.ring := by
  let a : Fin 2 → S.ring := fun i => ⟨_,S.contains 1 _ (hx k i)⟩
  have ha (i) : a i ∈ S.gr 1 := hx k i
  have h := adjoin_top S (Set.range a) (fun _ i => ⟨_,⟨i,rfl⟩,rfl⟩) (by simp)
  refine ⟨⟨a,fun i => ⟨rfl,ha i⟩,h,?_,Proj.iSup_basicOpen_eq_top' S.gr a
    (fun i => ⟨1,ha i⟩) h⟩,standard_two S.gr _ h ?_,finite_gen S.gr _ (Set.finite_range a) h⟩
  · intro n f _
    have he : Algebra.adjoin (S.gr 0) (S.gr 1 : Set S.ring) = ⊤ :=
      top_unique (h.ge.trans (Algebra.adjoin_mono (Set.range_subset_iff.mpr ha)))
    rw [he]; trivial
  · rintro _ ⟨i,rfl⟩; exact Or.inl (ha i)

private lemma minus (S : Side k true) :
    negative S ∧ Standard S.gr 2 ∧ Algebra.FiniteType (S.gr 0) S.ring := by
  let b : S.ring := ⟨_,S.contains 1 _ (hy k)⟩
  let c : S.ring := ⟨_,S.contains 2 _ (hz k)⟩
  let a : Fin 2 → S.ring := fun i => ⟨_,S.contains 1 _ ((hx k i).mul (hz k))⟩
  have hb : b ∈ S.gr 1 := hy k
  have hc : c ∈ S.gr 2 := hz k
  have ha (i) : a i ∈ S.gr 1 := (hx k i).mul (hz k)
  let E := insert b (insert c (Set.range a))
  have h := adjoin_top S E (by simp) (fun _ =>
    ⟨⟨b,by simp [E],rfl⟩,⟨c,by simp [E],rfl⟩, fun i => ⟨a i,by simp [E],rfl⟩⟩)
  have hd : ∀ f ∈ E, f ∈ S.gr 1 ∨ f ∈ S.gr 2 := by
    rintro f (rfl|rfl|⟨i,rfl⟩)
    · exact Or.inl hb
    · exact Or.inr hc
    · exact Or.inl (ha i)
  refine ⟨⟨b,c,a,rfl,hb,rfl,hc,fun i => ⟨rfl,ha i⟩,h,?_⟩,standard_two S.gr _ h hd,
    finite_gen S.gr E (((Set.finite_range a).insert c).insert b) h⟩
  have cover := Proj.iSup_basicOpen_eq_top' S.gr (fun f : E => f.val)
    (fun f => (hd f f.property).elim (fun e => ⟨1,e⟩) (fun e => ⟨2,e⟩))
    (by simpa using h)
  apply top_unique
  rw [← cover]
  apply iSup_le
  rintro ⟨f,hf⟩
  change Proj.basicOpen S.gr f ≤ _
  rcases hf with rfl|rfl|⟨i,rfl⟩
  · exact le_sup_left
  · exact le_sup_right
  · have hi := mem_zero S (x k i * x k i * z k) (inv_le k (Or.inr ⟨(i,i),rfl⟩))
    let t : S.ring := ⟨_,S.contains 0 _ hi⟩
    have eq : a i ^ 2 = t * c := by
      apply Subtype.ext
      change (x k i * z k)^2 = (x k i * x k i * z k) * z k
      rw [pow_two]; ac_rfl
    apply le_trans _ le_sup_right
    change ProjectiveSpectrum.basicOpen S.gr (a i) ≤ ProjectiveSpectrum.basicOpen S.gr c
    rw [← ProjectiveSpectrum.basicOpen_pow S.gr (a i) 2 (by decide),eq,
      ProjectiveSpectrum.basicOpen_mul]
    exact inf_le_right

open CategoryTheory TopologicalSpace
open SchemeFoundations.LineBundleSpecs (IsLineBundle nonvanishing tensorPower)
open SchemeFoundations.LineBundles (tensorUnitLeft pullbackIsLineBundle powerIsLineBundle)
open private basicOpen_ratio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private basicOpen_eq_inf_nonvanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private pullSection_nonvanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
open private nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.ProjTwistingLine (ratio)
set_option backward.isDefEq.respectTransparency false

section
variable {B : Type u} [CommRing B] {G : ℕ → AddSubgroup B} [GradedRing G]
  {M : LineBundle (Proj G)}

private lemma affine_frames (ht : Twist G 1 M) :
    ∀ x : Proj G, ∃ t : Γ(M.val, ⊤), x ∈ nonvanishing t ∧ IsAffineOpen (nonvanishing t) := by
  obtain ⟨cover,t,ht⟩ := ht
  have covers (x : Proj G) : ∃ f : G 1, x ∈ Proj.basicOpen G f.val := by
    apply Opens.mem_iSup.mp
    rw [cover]; trivial
  intro x
  obtain ⟨f,hf⟩ := covers x
  have eq : nonvanishing (t f) = Proj.basicOpen G f.val := by
    ext p
    obtain ⟨g,hg⟩ := covers p
    have he := (basicOpen_eq_inf_nonvanishing M.property (t f) (t g) (ht g).1
      (Proj.awayToSection G g.val (ratio G g.property f.property)) ((ht g).2 f)).symm.trans
      (basicOpen_ratio G g.property f.property)
    exact ⟨fun h => (show p ∈ Proj.basicOpen G g.val ⊓ Proj.basicOpen G f.val from
      he ▸ (show p ∈ Proj.basicOpen G g.val ⊓ nonvanishing (t f) from ⟨hg,h⟩)).2,
      fun h => (show p ∈ Proj.basicOpen G g.val ⊓ nonvanishing (t f) from
        he.symm ▸ (show p ∈ Proj.basicOpen G g.val ⊓ Proj.basicOpen G f.val from ⟨hg,h⟩)).2⟩
  refine ⟨t f,?_⟩
  rw [eq]
  exact ⟨hf, Proj.isAffineOpen_basicOpen G _ f.property Nat.one_pos⟩

private lemma transfer (ht : Twist G 1 M) {X : Scheme.{u}} [CompactSpace X]
    (f : X ⟶ Proj G) [IsIso f] (N : X.Modules)
    (a : (Scheme.Modules.pullback f).obj M.val ≅ N) :
    ∃ h : IsLineBundle N, IsAmple ⟨N,h⟩ := by
  have hN : IsLineBundle N := by
    intro p
    obtain ⟨U,hp,⟨b⟩⟩ := pullbackIsLineBundle f _ M.property p
    exact ⟨U,hp,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso a.symm ≪≫ b⟩⟩
  refine ⟨hN,SchemeFoundations.SectionDenominators.ampleBasis X ⟨N,hN⟩ ?_⟩
  intro p
  obtain ⟨t,hp,ha⟩ := affine_frames ht (f p)
  let e := a ≪≫ (tensorUnitLeft N).symm
  have h1 : IsLineBundle (tensorPower N 1) := powerIsLineBundle X N hN (.ofNat 1)
  refine ⟨_,⟨ha.preimage f,1,Nat.one_pos,e.hom.app ⊤ (pullSection f t),?_⟩,hp⟩
  exact (nonvanishing_iso (pullbackIsLineBundle f _ M.property) h1 e _).trans
    (pullSection_nonvanishing f M.property t)

private lemma relative {X Y : Scheme.{u}} [IsAffine Y] (p : X ⟶ Y) [QuasiCompact p]
    (L : LineBundle X) (e : X ≅ Proj G) (ht : Twist G 1 M)
    (a : (modulePullback e.hom).obj M.val ≅ L.val) : IsRelativelyAmple p L := by
  intro y
  refine ⟨⟨⊤,isAffineOpen_top _⟩,trivial,?_⟩
  let U := p ⁻¹ᵁ (⊤ : Y.Opens)
  have hi : IsIso U.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by
    rw [Scheme.Opens.opensRange_ι]; exact p.preimage_top)
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace U.ι
  refine ⟨inferInstance,transfer ht (U.ι ≫ e.hom) (L.val.restrict U.ι) ?_⟩
  exact (Scheme.Modules.pullbackComp U.ι e.hom).symm.app _ ≪≫
    (Scheme.Modules.pullback U.ι).mapIso a ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app _
end

private lemma geometry (S : Side k s) : S.geometry := by
  obtain ⟨hs,ht⟩ : Standard S.gr 2 ∧ Algebra.FiniteType (S.gr 0) S.ring := by
    cases s
    · exact (plus S).2
    · exact (minus S).2
  obtain ⟨V⟩ := Veronese.existence S.gr 2 (by decide)
  obtain ⟨e,he⟩ := Veronese.comparison S.gr 2 (by decide) V
  obtain ⟨hp,L,M,hL,hM,hv,_,⟨a⟩⟩ := Veronese.embedding S.gr ht 2 (by decide) hs V e he
  exact ⟨hs,hp,L,hL,hv,relative _ L e hM a⟩

theorem result : Specs.GeoVolumeTwo.FranciaGrading.result.{u} := by
  intro k _ _ _
  exact ⟨invariant_generation k, inferInstance, normal k, side_exists k,
    fun _ S => ⟨base S,geometry S⟩,fun S => (plus S).1,fun S => (minus S).1⟩

end GeoVolumeTwo.FranciaGrading
