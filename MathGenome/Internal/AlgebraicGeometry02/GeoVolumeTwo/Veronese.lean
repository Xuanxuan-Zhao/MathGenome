import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Veronese
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReesProjectiveEmbedding
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

open DirectSum SetLike
open scoped DirectSum
open Specs.GeoVolumeTwo.Veronese

universe u
noncomputable section
namespace GeoVolumeTwo.Veronese
variable {R : Type u} [CommRing R] (A : ℕ → AddSubgroup R) [GradedRing A]

private theorem component (d : ℕ) (hd : 0 < d) (B : Subring R)
    (x : ⨁ n, piece A d B n) (i : ℕ) :
    (decompose A ((DirectSum.coeAddMonoidHom (piece A d B) x : B) : R) (d * i) : R) =
      ((x i).val : R) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp [decompose_add, hx, hy]
  | of j y =>
    rw [DirectSum.coeAddMonoidHom_of]
    have hy : (y.val : R) ∈ A (d * j) := y.property
    by_cases h : i = j
    · subst i
      rw [of_eq_same, decompose_of_mem_same A hy]
    · rw [of_eq_of_ne _ _ _ h, decompose_of_mem_ne A hy
        (fun he => h (Nat.eq_of_mul_eq_mul_left hd he.symm))]
      rfl

theorem existence : Specs.GeoVolumeTwo.Veronese.existence.{u} := by
  intro R _ A _ d hd
  let B := Subring.closure {x : R | ∃ n, x ∈ A (d * n)}
  have hc : ∀ n, ∀ x ∈ A (d * n), x ∈ B :=
    fun n x hx => Subring.subset_closure (show ∃ m, x ∈ A (d * m) from ⟨n, hx⟩)
  let gm : GradedMonoid (piece A d B) := {
    one_mem := show (1 : R) ∈ A (d * 0) by simpa using one_mem_graded A
    mul_mem := by
      intro i j x y hx hy
      change (x : R) * (y : R) ∈ A (d * (i + j))
      rw [mul_add]
      exact mul_mem_graded (show (x : R) ∈ A (d * i) from hx)
        (show (y : R) ∈ A (d * j) from hy) }
  suffices h : IsInternal (piece A d B) from
    ⟨B, hc, { toGradedMonoid := gm, toDecomposition := h.chooseDecomposition }⟩
  constructor
  · intro x y he
    ext i
    exact (component A d hd B x i).symm.trans (by rw [he, component A d hd B y i])
  · let φ := B.subtype.comp (coeRingHom (piece A d B))
    have h : B ≤ φ.range := by
      apply Subring.closure_le.mpr
      rintro x ⟨i, hi⟩
      refine ⟨of (fun n => piece A d B n) i ⟨⟨x, hc i x hi⟩, hi⟩, ?_⟩
      simp [φ]
    intro x
    obtain ⟨y, hy⟩ := h x.property
    exact ⟨y, Subtype.ext hy⟩

private def low (A : ℕ → AddSubgroup R) (N : ℕ) : Set R :=
  {x | ∃ i ≤ N, x ∈ A i}

private theorem bounded (h : Algebra.FiniteType (A 0) R) :
    ∃ N, Algebra.adjoin (A 0) (low A N) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := h.out
  let t (x : R) := (decompose A x).support
  refine ⟨s.sup (fun x => (t x).sup id), top_unique ?_⟩
  rw [← hs]
  apply Algebra.adjoin_le
  intro x hx
  rw [← sum_support_decompose A x]
  apply sum_mem
  intro i hi
  apply Algebra.subset_adjoin
  exact ⟨i, le_trans (Finset.le_sup (f := id) (show i ∈ t x from hi))
    (Finset.le_sup (f := fun x => (t x).sup id) hx), Subtype.property _⟩

private def Pack (e b : ℕ) (x : R) : Prop :=
  ∃ (l : List R) (y : R) (k : ℕ), (∀ z ∈ l, z ∈ A e) ∧
    y ∈ A k ∧ k ≤ b ∧ l.prod * y = x

private theorem singlePack (i e : ℕ) (he : 0 < e) (hi : i ∣ e) (x : R)
    (hx : x ∈ Submonoid.closure (A i : Set R)) :
    ∃ (l : List R) (y : R) (k : ℕ), (∀ z ∈ l, z ∈ A e) ∧
      y ∈ A k ∧ k < e ∧ i ∣ k ∧ l.prod * y = x := by
  induction hx using Submonoid.closure_induction_left with
  | one => exact ⟨[], 1, 0, by simp, one_mem_graded A, he, dvd_zero _, by simp⟩
  | mul_left x hx z _ ih =>
    obtain ⟨l, y, k, hl, hy, hk, hd, rfl⟩ := ih
    have hm := mul_mem_graded (show x ∈ A i from hx) hy
    have hle : i + k ≤ e := by
      obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hd
      rw [add_comm, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left hk)
    rcases hle.eq_or_lt with h|h
    · refine ⟨(x * y) :: l, 1, 0, ?_, one_mem_graded A, he, dvd_zero _, ?_⟩
      · rw [h] at hm
        simp [hm]; exact hl
      · rw [List.prod_cons, mul_one]; ac_rfl
    · exact ⟨l, x*y, i+k, hl, hm, h, dvd_add (dvd_refl _) hd, by ac_rfl⟩

private theorem packets (N e : ℕ) (he : 0 < e) (hd : ∀ i, 0 < i → i ≤ N → i ∣ e)
    (x : R) (hx : x ∈ Submonoid.closure (low A N)) : Pack A e (N * e) x := by
  induction N generalizing x with
  | zero =>
    have h : x ∈ A 0 := by
      induction hx using Submonoid.closure_induction_left with
      | one => exact one_mem_graded A
      | mul_left x hx y _ ih =>
        obtain ⟨i, hi, h⟩ := hx
        have := Nat.eq_zero_of_le_zero hi
        subst i
        exact mul_mem_graded h ih
    exact ⟨[], x, 0, by simp, h, Nat.zero_le _, by simp⟩
  | succ N ih =>
    have hh : low A (N+1) ⊆ low A N ∪ (A (N+1) : Set R) := by
      rintro y ⟨i, hi, h⟩
      rcases hi.eq_or_lt with rfl|hlt
      · exact Or.inr h
      · exact Or.inl ⟨i, Nat.le_of_lt_succ hlt, h⟩
    have hx' := Submonoid.closure_mono hh hx
    rw [Submonoid.closure_union, Submonoid.mem_sup] at hx'
    obtain ⟨u, hu, v, hv, rfl⟩ := hx'
    obtain ⟨l,y,k,hl,hy,hk,rfl⟩ := ih (fun i h h' => hd i h (by omega)) u hu
    obtain ⟨m,z,j,hm,hz,hj,_,rfl⟩ := singlePack A _ e he (hd _ (by omega) le_rfl) v hv
    refine ⟨l ++ m, y*z, k+j, ?_, mul_mem_graded hy hz, ?_, ?_⟩
    · intro a ha; exact (List.mem_append.mp ha).elim (hl a) (hm a)
    · rw [Nat.succ_mul]; omega
    · rw [List.prod_append]; ac_rfl

private theorem listDegree (e : ℕ) (l : List R) (hl : ∀ z ∈ l, z ∈ A e) :
    l.prod ∈ A (l.length * e) := by
  induction l with
  | nil => simpa using one_mem_graded A
  | cons a l ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm, List.prod_cons]
    exact mul_mem_graded (hl a (by simp)) (ih fun z hz => hl z (by simp [hz]))

private theorem regroup (r e : ℕ) (he : 0 < e) (y : R) (k : ℕ)
    (hy : y ∈ A k) (hk : k ≤ r * e) (n : ℕ) (l : List R)
    (hl : ∀ z ∈ l, z ∈ A e) (h : l.length * e + k = r * e * n) :
    l.prod * y ∈ Algebra.adjoin (A 0) (A (r * e) : Set R) := by
  induction n generalizing l with
  | zero =>
    have hm := mul_mem_graded (listDegree A e l hl) hy
    rw [h, mul_zero] at hm
    exact (Algebra.adjoin (A 0) (A (r * e) : Set R)).algebraMap_mem ⟨_, hm⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [zero_add, mul_one] at h
      apply Algebra.subset_adjoin
      exact h ▸ mul_mem_graded (listDegree A e l hl) hy
    have hle : r ≤ l.length := by
      rw [Nat.mul_succ] at h
      have ht := Nat.mul_le_mul_left (r * e) (show 1 ≤ n by omega)
      rw [mul_one] at ht
      exact le_of_not_gt fun hlt => by
        have := Nat.mul_lt_mul_of_pos_right hlt he
        omega
    have ht := listDegree A e (l.take r) (fun a ha => hl a (List.mem_of_mem_take ha))
    rw [List.length_take, min_eq_left hle] at ht
    have hd := ih (l.drop r) (fun a ha => hl a (List.mem_of_mem_drop ha)) (by
      rw [List.length_drop, Nat.sub_mul]
      rw [Nat.mul_succ] at h
      have := Nat.mul_le_mul_right e hle
      omega)
    rw [← List.take_append_drop r l, List.prod_append, mul_assoc]
    exact mul_mem (Algebra.subset_adjoin ht) hd

theorem generation : Specs.GeoVolumeTwo.Veronese.generation.{u} := by
  intro R _ A _ h
  obtain ⟨N, hN⟩ := bounded A h
  let e := N.factorial
  have he := Nat.factorial_pos N
  let d := (N+1) * e
  refine ⟨d, Nat.mul_pos (Nat.succ_pos _) he, ?_⟩
  intro n x hx
  have ht : x ∈ Submodule.span (A 0) (Submonoid.closure (low A N) : Set R) := by
    rw [← Algebra.adjoin_eq_span, hN]
    trivial
  suffices hh : (decompose A x (d * n) : R) ∈ Algebra.adjoin (A 0) (A d : Set R) by
    rwa [decompose_of_mem_same A hx] at hh
  clear hx
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,y,k,hl,hy,hk,rfl⟩ := packets A N e he (fun _ => Nat.dvd_factorial) x hx
    by_cases hdeg : l.length * e + k = d * n
    · rw [decompose_of_mem_same A (show l.prod * y ∈ A (d * n) by
        rw [← hdeg]; exact mul_mem_graded (listDegree A e l hl) hy)]
      exact regroup A (N+1) e he y k hy (hk.trans (Nat.mul_le_mul_right e (by omega))) n l hl hdeg
    · rw [decompose_of_mem_ne A (mul_mem_graded (listDegree A e l hl) hy) hdeg]
      exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [decompose_add, DFinsupp.add_apply, AddSubgroup.coe_add]
    exact add_mem hx hy
  | smul a x _ ih =>
    change (decompose A (a.val * x) (d * n) : R) ∈ _
    rw [coe_decompose_mul_of_left_mem_of_le A a.property (Nat.zero_le _), Nat.sub_zero]
    exact mul_mem ((Algebra.adjoin (A 0) (A d : Set R)).algebraMap_mem a) ih

open HomogeneousLocalization AlgebraicGeometry CategoryTheory

private theorem locInj {S : Type u} [CommRing S] (g : R →+* S)
    (hg : Function.Injective g) (M : Submonoid R) (T : Submonoid S)
    (he : M.map g = T) :
    Function.Injective (IsLocalization.map (Localization T) g
      (show M ≤ T.comap g from Submonoid.map_le_iff_le_comap.mp he.le) :
        Localization M →+* Localization T) := by
  subst T
  exact IsLocalization.map_injective_of_injective M _ _ hg

variable {A} {d : ℕ} (V : Model A d) {n : ℕ} {f : V.ring}

private def loc (f : V.ring) : Localization.Away f →+* Localization.Away (f : R) :=
  IsLocalization.map (T := Submonoid.powers (f : R)) _ V.ring.subtype (Submonoid.map_le_iff_le_comap.mp
    (Submonoid.map_powers V.ring.subtype f).le)

private theorem locMk (hf : f ∈ V.gr n) (m : ℕ) (x : V.ring) (hx : x ∈ V.gr (m • n)) :
    loc V f (Away.mk V.gr hf m x hx).val =
      (Away.mk A (V.includeMem hf) m (x : R)
        (by simpa only [smul_eq_mul, mul_left_comm d m] using V.includeMem hx)).val := by
  simp only [loc, Away.val_mk, Localization.mk_eq_mk', IsLocalization.map_mk']
  rfl

private theorem chart (hf : f ∈ V.gr n) :
    ∃ a : Away V.gr f ≃+* Away A (f : R),
      ∀ (m : ℕ) (x : V.ring) (hx : x ∈ V.gr (m • n)),
        a (Away.mk V.gr hf m x hx) =
          Away.mk A (V.includeMem hf) m (x : R)
            (by simpa only [smul_eq_mul, mul_left_comm d m] using V.includeMem hx) := by
  have h : ∀ z : Away V.gr f, ∃ w : Away A (f : R), w.val = loc V f z.val := by
    intro z
    obtain ⟨m,x,hx,rfl⟩ := Away.mk_surjective V.gr hf z
    exact ⟨_, (locMk V hf m x hx).symm⟩
  choose a ha using h
  let φ : Away V.gr f →+* Away A (f : R) := {
    toFun := a
    map_one' := by apply val_injective; simp [ha]
    map_zero' := by apply val_injective; simp [ha]
    map_add' := by intros; apply val_injective; simp [ha]
    map_mul' := by intros; apply val_injective; simp [ha] }
  have hm (m : ℕ) (x : V.ring) (hx : x ∈ V.gr (m • n)) :
      φ (Away.mk V.gr hf m x hx) =
        Away.mk A (V.includeMem hf) m (x : R)
          (by simpa only [smul_eq_mul, mul_left_comm d m] using V.includeMem hx) :=
    val_injective _ ((ha _).trans (locMk V hf m x hx))
  refine ⟨RingEquiv.ofBijective φ ⟨?_, ?_⟩, hm⟩
  · intro x y hxy
    apply val_injective
    apply locInj V.ring.subtype (fun _ _ h => Subtype.ext h) _ _ (Submonoid.map_powers _ f)
    exact (ha x).symm.trans ((congrArg val hxy).trans (ha y))
  · intro z
    obtain ⟨m,x,hx,rfl⟩ := Away.mk_surjective A (V.includeMem hf) z
    have h' : x ∈ A (d * (m • n)) := by
      simpa only [smul_eq_mul, mul_left_comm d m] using hx
    exact ⟨_, hm m ⟨x, V.contains _ _ h'⟩ h'⟩


private def eqv (hf : f ∈ V.gr n) := (chart V hf).choose

private lemma eqvMk (hf : f ∈ V.gr n) (m : ℕ) (x : V.ring) (hx : x ∈ V.gr (m • n)) :
    eqv V hf (Away.mk V.gr hf m x hx) =
      Away.mk A (V.includeMem hf) m (x : R)
        (by simpa only [smul_eq_mul, mul_left_comm d m] using V.includeMem hx) :=
  (chart V hf).choose_spec m x hx

private def specIso (hf : f ∈ V.gr n) :
    Spec (CommRingCat.of (Away A (f : R))) ≅ Spec (CommRingCat.of (Away V.gr f)) :=
  Scheme.Spec.mapIso (eqv V hf).toCommRingCatIso.op

set_option backward.isDefEq.respectTransparency false in
@[reassoc] private lemma overlap {m k : ℕ} {g x : V.ring} (hf : f ∈ V.gr n) (hg : g ∈ V.gr m)
    (hx : x ∈ V.gr k) (h : x = f * g) :
    Spec.map (CommRingCat.ofHom (awayMap A (V.includeMem hg)
      (show (x : R) = (f : R) * (g : R) from congrArg Subtype.val h))) ≫ (specIso V hf).hom =
    (specIso V hx).hom ≫ Spec.map (CommRingCat.ofHom (awayMap V.gr hg h)) := by
  change _ ≫ Spec.map (CommRingCat.ofHom (eqv V hf).toRingHom) =
    Spec.map (CommRingCat.ofHom (eqv V hx).toRingHom) ≫ _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro z
  obtain ⟨r,y,hy,rfl⟩ := Away.mk_surjective V.gr hf z
  change awayMap A (V.includeMem hg) (show (x : R) = (f : R) * (g : R) from congrArg Subtype.val h) (eqv V hf _) = eqv V hx (awayMap V.gr hg h _)
  rw [eqvMk, awayMap_mk, awayMap_mk]
  by_cases he : x = 0
  · let : Subsingleton (Away A (x : R)) := HomogeneousLocalization.subsingleton A (x := .powers (x : R)) ⟨1, by simp [he]⟩
    exact Subsingleton.elim _ _
  have hdeg := degree_eq_of_mem_mem V.gr hx (show x ∈ V.gr (n+m) by
    rw [h]; exact mul_mem_graded hf hg) he
  subst k
  rw [eqvMk V hx]
  apply val_injective; simp

private abbrev Idx := Σ i : PNat, V.gr i
private abbrev elem (i : Idx V) : V.ring := i.2.val

set_option backward.isDefEq.respectTransparency false
private theorem covers (hd : 0 < d) (x : Proj A) :
    ∃ i : Idx V, x ∈ Proj.basicOpen A (elem V i : R) := by
  let i : Σ j : PNat, A j := (Proj.affineOpenCover A).idx x
  have hi : x ∈ (Proj.awayι A i.2.val i.2.property i.1.property).opensRange :=
    (Proj.affineOpenCover A).covers x
  rw [Proj.opensRange_awayι] at hi
  have ht : i.2.val ^ d ∈ A (d * i.1.val) := pow_mem_graded d i.2.property
  refine ⟨⟨i.1, ⟨⟨_, V.contains _ _ ht⟩, ht⟩⟩, ?_⟩
  change x ∈ ProjectiveSpectrum.basicOpen A (i.2.val ^ d)
  rw [ProjectiveSpectrum.basicOpen_pow A _ d hd]
  exact hi

private def cover (hd : 0 < d) : (Proj A).AffineOpenCover where
  I₀ := Idx V
  X i := CommRingCat.of (Away A (elem V i : R))
  f i := Proj.awayι A _ (V.includeMem i.2.property) (Nat.mul_pos hd i.1.property)
  idx x := (covers V hd x).choose
  covers x := by
    change x ∈ (Proj.awayι A _ _ _).opensRange
    rw [Proj.opensRange_awayι]
    exact (covers V hd x).choose_spec

private abbrev left (hd : 0 < d) (i : Idx V) :=
  Proj.awayι A (elem V i : R) (V.includeMem i.2.property) (Nat.mul_pos hd i.1.property)
private abbrev right (i : Idx V) :=
  Proj.awayι V.gr (elem V i) i.2.property i.1.property
private abbrev E (i : Idx V) := specIso V i.2.property

open CategoryTheory.Limits
private theorem forwards (hd : 0 < d) :
    ∃ p : Proj A ⟶ Proj V.gr, ∀ i : Idx V, left V hd i ≫ p = (E V i).hom ≫ right V i := by
  let F : ∀ i : (cover V hd).openCover.I₀, (cover V hd).openCover.X i ⟶ Proj V.gr :=
    fun i => (E V i).hom ≫ right V i
  suffices h : ∀ i j : Idx V, pullback.fst (left V hd i) (left V hd j) ≫ F i =
      pullback.snd (left V hd i) (left V hd j) ≫ F j from
    ⟨_, (cover V hd).openCover.ι_glueMorphisms F h⟩
  intro i j
  let x := elem V i * elem V j
  have hx : x ∈ V.gr (i.1.val + j.1.val) := mul_mem_graded i.2.property j.2.property
  apply (cancel_epi (Proj.pullbackAwayιIso A (V.includeMem i.2.property)
    (Nat.mul_pos hd i.1.property) (V.includeMem j.2.property) (Nat.mul_pos hd j.1.property)
    (show (x : R) = _ from rfl)).inv).mp
  dsimp only [F, E, left, right]
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
    overlap_assoc V i.2.property j.2.property hx rfl,
    overlap_assoc V j.2.property i.2.property hx (mul_comm _ _),
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  rfl

@[reassoc] private lemma overlapInv {m k : ℕ} {g x : V.ring} (hf : f ∈ V.gr n) (hg : g ∈ V.gr m)
    (hx : x ∈ V.gr k) (h : x = f * g) :
    Spec.map (CommRingCat.ofHom (awayMap V.gr hg h)) ≫ (specIso V hf).inv =
    (specIso V hx).inv ≫ Spec.map (CommRingCat.ofHom (awayMap A (V.includeMem hg)
      (show (x : R) = (f : R) * (g : R) from congrArg Subtype.val h))) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← overlap V hf hg hx h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem backwards (hd : 0 < d) :
    ∃ p : Proj V.gr ⟶ Proj A, ∀ i : Idx V, right V i ≫ p = (E V i).inv ≫ left V hd i := by
  let C := (Proj.affineOpenCover V.gr).openCover
  let F : ∀ i : C.I₀, C.X i ⟶ Proj A := fun i => (E V i).inv ≫ left V hd i
  suffices h : ∀ i j : Idx V, pullback.fst (right V i) (right V j) ≫ F i =
      pullback.snd (right V i) (right V j) ≫ F j from
    ⟨_, C.ι_glueMorphisms F h⟩
  intro i j
  let x := elem V i * elem V j
  have hx : x ∈ V.gr (i.1.val + j.1.val) := mul_mem_graded i.2.property j.2.property
  apply (cancel_epi (Proj.pullbackAwayιIso V.gr i.2.property
    i.1.property j.2.property j.1.property (show x = _ from rfl)).inv).mp
  dsimp only [F, E, left, right]
  rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc,
    overlapInv_assoc V i.2.property j.2.property hx rfl,
    overlapInv_assoc V j.2.property i.2.property hx (mul_comm _ _),
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  rfl

private def baseEqv : V.gr 0 ≃+* A 0 where
  toFun x := ⟨x.val, by simpa using V.includeMem x.property⟩
  invFun y :=
    have h : y.val ∈ A (d * 0) := by simpa using y.property
    ⟨⟨_, V.contains _ _ h⟩, h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem eqvBase (hf : f ∈ V.gr n) (a : V.gr 0) :
    eqv V hf (fromZeroRingHom V.gr (.powers f) a) =
      fromZeroRingHom A (.powers (f : R)) (baseEqv V a) := by
  have h : a.val ∈ V.gr (0 • n) := by simp
  have he : fromZeroRingHom V.gr (.powers f) a = Away.mk V.gr hf 0 a.val h := by
    apply val_injective
    rw [Away.val_mk]
    change Localization.mk a.val (1 : Submonoid.powers f) = _
    simp; rfl
  rw [he, eqvMk]
  apply val_injective
  rw [Away.val_mk]
  change _ = Localization.mk (a.val : R) (1 : Submonoid.powers (f : R))
  simp; rfl

theorem comparison : Specs.GeoVolumeTwo.Veronese.comparison.{u} := by
  intro R _ A _ d hd V
  obtain ⟨p,hp⟩ := forwards V hd
  obtain ⟨q,hq⟩ := backwards V hd
  have hpq : p ≫ q = 𝟙 _ := by
    apply (cover V hd).openCover.hom_ext
    intro i
    change left V hd i ≫ p ≫ q = left V hd i ≫ 𝟙 _
    rw [← Category.assoc, hp, Category.assoc, hq, Iso.hom_inv_id_assoc, Category.comp_id]
  have hqp : q ≫ p = 𝟙 _ := by
    apply (Proj.affineOpenCover V.gr).openCover.hom_ext
    intro i
    change right V i ≫ q ≫ p = right V i ≫ 𝟙 _
    rw [← Category.assoc, hq, Category.assoc, hp, Iso.inv_hom_id_assoc, Category.comp_id]
  refine ⟨⟨p,q,hpq,hqp⟩, ⟨baseEqv V, fun x => rfl, ?_⟩, ?_⟩
  · apply (cover V hd).openCover.hom_ext
    intro i
    change left V hd i ≫ p ≫ _ = left V hd i ≫ _ ≫ _
    rw [← Category.assoc, hp, Category.assoc, ← Category.assoc (left V hd i)]
    dsimp only [left, right]
    rw [Proj.awayι_toSpecZero, Proj.awayι_toSpecZero]
    change Spec.map (CommRingCat.ofHom (eqv V i.2.property).toRingHom) ≫ _ = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (eqvBase V i.2.property)
  · intro n hn f hf
    exact ⟨eqv V hf, eqvMk V hf, hp ⟨⟨n,hn⟩, ⟨f,hf⟩⟩⟩

private theorem finiteWords (A : ℕ → AddSubgroup R) [GradedRing A] (s : Finset R)
    (hs : ∀ x ∈ s, ∃ i ≠ 0, x ∈ A i) (d : ℕ) :
    ∃ t : Set R, t.Finite ∧ ∀ x ∈ Submonoid.closure (s : Set R),
      ∃ k, x ∈ A k ∧ (k ≤ d → x ∈ t) := by
  classical
  let t : ℕ → Set R := Nat.rec {1} (fun _ t => insert 1 (Set.image2 (· * ·) (s : Set R) t))
  have ht (i : ℕ) : (t i).Finite := by
    induction i with
    | zero => exact Set.finite_singleton _
    | succ i ih => exact (s.finite_toSet.image2 (· * ·) ih).insert _
  refine ⟨t d, ht d, ?_⟩
  intro x hx
  suffices ∃ k, x ∈ A k ∧ ∀ m, k ≤ m → x ∈ t m by
    obtain ⟨k,hk,h⟩ := this
    exact ⟨k,hk,h d⟩
  induction hx using Submonoid.closure_induction_left with
  | one =>
    refine ⟨0,one_mem_graded A,?_⟩
    rintro (_|m) _
    · exact Set.mem_singleton _
    · exact Set.mem_insert _ _
  | mul_left x hx y _ ih =>
    obtain ⟨k,hk,ht'⟩ := ih
    obtain ⟨i,hi,hxi⟩ := hs x hx
    refine ⟨i+k,mul_mem_graded hxi hk,?_⟩
    rintro (_|m) h
    · omega
    · exact Or.inr ⟨x,hx,y,ht' m (by omega),rfl⟩

private theorem finiteDegree (A : ℕ → AddSubgroup R) [GradedRing A]
    [Algebra.FiniteType (A 0) R] (d : ℕ) :
    ∃ t : Set R, t.Finite ∧ t ⊆ A d ∧ (A d : Set R) ⊆ Algebra.adjoin (A 0) t := by
  obtain ⟨s,hs,h⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero A
  obtain ⟨t,ht,hk⟩ := finiteWords A s h d
  let u := t ∩ (A d : Set R)
  refine ⟨u, ht.inter_of_left _, Set.inter_subset_right, ?_⟩
  intro x hx
  have hspan : x ∈ Submodule.span (A 0) (Submonoid.closure (s : Set R) : Set R) := by
    rw [← Algebra.adjoin_eq_span, hs]; trivial
  suffices hh : (decompose A x d : R) ∈ Algebra.adjoin (A 0) u by
    rwa [decompose_of_mem_same A (show x ∈ A d from hx)] at hh
  clear hx
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,hx',h⟩ := hk x hx
    by_cases he : k = d
    · subst k
      rw [decompose_of_mem_same A hx']
      exact Algebra.subset_adjoin (show x ∈ u from ⟨h le_rfl,hx'⟩)
    · rw [decompose_of_mem_ne A hx' he]; exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [decompose_add, DFinsupp.add_apply, AddSubgroup.coe_add]
    exact add_mem hx hy
  | smul a x _ ih =>
    change (decompose A (a.val * x) d : R) ∈ _
    rw [coe_decompose_mul_of_left_mem_of_le A a.property (Nat.zero_le _), Nat.sub_zero]
    exact mul_mem ((Algebra.adjoin (A 0) u).algebraMap_mem a) ih


private theorem generators [Algebra.FiniteType (A 0) R] (hs : Standard A d) :
    ∃ (n : ℕ) (s : Fin (n+1) → V.gr 1),
      Algebra.adjoin (V.gr 0) (Set.range fun i => (s i).val) = ⊤ := by
  classical
  obtain ⟨t,ht,htd,htg⟩ := finiteDegree A d
  let := ht.fintype
  let e := Fintype.equivFin t
  let s : Fin (Fintype.card t + 1) → V.gr 1 :=
    Fin.cons 0 (fun i =>
      let y := e.symm i
      have h : y.val ∈ A (d*1) := by simpa using htd y.property
      ⟨⟨_, V.contains _ _ h⟩,h⟩)
  let B := Algebra.adjoin (V.gr 0) (Set.range fun i => (s i).val)
  have lift (x : R) (hx : x ∈ Algebra.adjoin (A 0) t) : ∃ y : V.ring, y ∈ B ∧ y.val = x := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨(s (e ⟨x,hx⟩).succ).val, Algebra.subset_adjoin ⟨_,rfl⟩, ?_⟩
      simp [s]
    | algebraMap a =>
      refine ⟨_, B.algebraMap_mem ((baseEqv V).symm a), rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨u+v,add_mem hu hv,rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,hu,rfl⟩ := hx
      obtain ⟨v,hv,rfl⟩ := hy
      exact ⟨u*v,mul_mem hu hv,rfl⟩
  refine ⟨_,s,top_unique ?_⟩
  intro x _
  change x ∈ B
  rw [← sum_support_decompose V.gr x]
  apply sum_mem
  intro i _
  let y := decompose V.gr x i
  obtain ⟨z,hz,he⟩ := lift y.val (Algebra.adjoin_le htg (hs i _ (V.includeMem y.property)))
  exact (show z = y.val from Subtype.ext he) ▸ hz

open MvPolynomial
private def polynomial {K : Type u} [CommRing K] (b : K ≃+* V.gr 0)
    (s : Fin (n+1) → V.gr 1) :
    homogeneousSubmodule (Fin (n+1)) K →+*ᵍ V.gr where
  toRingHom := eval₂Hom ((algebraMap (V.gr 0) V.ring).comp b.toRingHom) (fun j => (s j).val)
  map_mem := by
    intro m p hp
    let c := (algebraMap (V.gr 0) V.ring).comp b.toRingHom
    let F := eval₂Hom c (fun j => (s j).val)
    change F p ∈ V.gr m
    rw [show F p = ∑ v ∈ p.support, F (monomial v (p.coeff v)) from
      (congrArg F p.as_sum).trans (map_sum F _ _)]
    apply sum_mem
    intro v hv
    dsimp only [F]
    rw [eval₂Hom_monomial]
    have hv' : v.prod (fun j k => (s j).val ^ k) ∈ V.gr m := by
      rw [(show p.IsHomogeneous m from hp).degree_eq_sum_deg_support hv]
      simpa only [Finsupp.prod, smul_eq_mul, mul_one] using
        SetLike.prod_pow_mem_graded V.gr (fun _ : Fin (n+1) => (1 : ℕ)) (fun j => (s j).val) v
          (F := v.support) (fun j _ => (s j).property)
    simpa only [zero_add] using mul_mem_graded (show c (p.coeff v) ∈ V.gr 0 from
      (b (p.coeff v)).property) hv'

omit [GradedRing A] in
private theorem polySurj {K : Type u} [CommRing K] (b : K ≃+* V.gr 0)
    (s : Fin (n+1) → V.gr 1)
    (hs : Algebra.adjoin (V.gr 0) (Set.range fun i => (s i).val) = ⊤) :
    Function.Surjective (polynomial V b s) := by
  intro x
  have h : x ∈ Algebra.adjoin (V.gr 0) (Set.range fun i => (s i).val) := hs.symm ▸ trivial
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨MvPolynomial.X i, eval₂Hom_X' _ _ _⟩
  | algebraMap a =>
    obtain ⟨y,rfl⟩ := b.surjective a
    exact ⟨C y, eval₂Hom_C _ _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u+v,map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u*v,map_mul _ _ _⟩
open Specs.SchemeFoundations
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProjTwistingLine
open SchemeFoundations.ReesProjectiveEmbedding
open private map_toSpecZero mapZero from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange
open SchemeFoundations.LineBundleSpecs (sectionMap)
open private pullSection_frame pullSection_restrict pullSection_restrict_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private restrictModule_comp restrictModule_refl appLE_ratio from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open SchemeFoundations.LineBundles (pullbackLineBundle)

private lemma pullFrame {X Y : Scheme.{u}} (p : X ⟶ Y) {W U : Y.Opens} {U' : X.Opens}
    (h : U ≤ W) (e : p ⁻¹ᵁ U = U') {M : Y.Modules} (s : Γ(M,W))
    (hs : IsIso (sectionMap (restrictModule h s))) :
    IsIso (sectionMap (restrictModule (e.ge.trans (p.preimage_mono h)) (pullSection p s))) := by
  subst U'
  rw [← pullSection_restrict p h s]
  exact pullSection_frame p _ hs

private lemma pullValue {X Y : Scheme.{u}} (p : X ⟶ Y) {W U : Y.Opens} {U' : X.Opens}
    (h : U ≤ W) (e : U' ≤ p ⁻¹ᵁ U) {M : Y.Modules} (s t : Γ(M,W)) (a : Γ(Y,U))
    (hs : restrictModule h t = a • restrictModule h s) :
    restrictModule (e.trans (p.preimage_mono h)) (pullSection p t) =
      p.appLE U U' e a • restrictModule (e.trans (p.preimage_mono h)) (pullSection p s) := by
  have hh := pullSection_restrict_smul p e a (restrictModule h s)
  rw [← hs, pullSection_restrict, pullSection_restrict, restrictModule_comp, restrictModule_comp] at hh
  exact hh

private def Framed {X : Scheme.{u}} {I : Type u} (M : X.Modules)
    (U : I → X.Opens) (a : ∀ i : I, I → Γ(X, U i)) : Prop :=
  ∃ s : I → Γ(M,⊤), ∀ i,
    IsIso (sectionMap (restrictModule (le_top : U i ≤ ⊤) (s i))) ∧
    ∀ j, restrictModule (le_top : U i ≤ ⊤) (s j) =
      a i j • restrictModule (le_top : U i ≤ ⊤) (s i)

private lemma pullFramed {X Y : Scheme.{u}} (p : X ⟶ Y) {I J : Type u} (r : J → I)
    {M : Y.Modules} {U : I → Y.Opens} {a : ∀ i : I, I → Γ(Y, U i)}
    {W : J → X.Opens} {b : ∀ j : J, J → Γ(X, W j)}
    (h : Framed M U a) (e : ∀ j, p ⁻¹ᵁ U (r j) = W j)
    (ha : ∀ j k, p.appLE _ _ (e j).ge (a (r j) (r k)) = b j k) :
    Framed ((Scheme.Modules.pullback p).obj M) W b := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun j => pullSection p (s (r j)), fun j =>
    ⟨pullFrame p le_top (e j) _ (hs (r j)).1, fun k => ?_⟩⟩
  rw [← ha]
  exact pullValue p le_top (e j).ge _ _ _ ((hs (r j)).2 (r k))

private abbrev Opens1 {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (D : ℕ → σ) [GradedRing D] (x : D 1) := Proj.basicOpen D x.val

private abbrev ratios {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (D : ℕ → σ) [GradedRing D] (x y : D 1) : Γ(Proj D, Opens1 D x) :=
  Proj.awayToSection D x.val (ratio D x.property y.property)

private theorem polyFrames {S : Scheme.{u}} [IsAffine S] (B : RelativeProj.QCGradedAlgebra S)
    (G : RelativeProj.Gluing B (relativeProj S B)) (T : TwistingData G (ProjTwistingLine.twisting S B))
    (U : S.affineOpens) (ht : U.val = ⊤) :
    Framed ((Scheme.Modules.pullback (G.ι.app U)).obj (ProjTwistingLine.twisting S B))
      (Opens1 (B.grading U.val)) (ratios (B.grading U.val)) := by
  obtain ⟨U,hu⟩ := U
  change U = ⊤ at ht
  subst U
  let W : S.affineOpens := ⟨⊤,hu⟩
  let p := G.ι.app W
  have e (f : LocalDegreeOne B W) : p ⁻¹ᵁ standardOpen G W f = Opens1 (B.grading W.val) f :=
    p.preimage_image_eq _
  refine ⟨fun f => pullSection p (T.sections W f), fun f =>
    ⟨pullFrame p (standardOpen_le G W f) (e f) _ (T.isFrame W f), fun g => ?_⟩⟩
  have h := pullValue p _ (e f).ge _ _ _ (T.value W f g)
  have he : p.appLE _ _ (e f).ge (chartRatio G W f g) = ratios (B.grading W.val) f g := by
    have hh := ConcreteCategory.congr_hom (p.appIso (Opens1 (B.grading W.val) f)).inv_hom_id (ratios (B.grading W.val) f g)
    rw [Scheme.Hom.appIso_hom'] at hh
    exact hh
  rw [he] at h
  exact h

private lemma quotientFrames {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    {D : ℕ → σ} [GradedRing D] (φ : D →+*ᵍ A) (hφ : Function.Surjective φ)
    (hi : HomogeneousIdeal.irrelevant A ≤ (HomogeneousIdeal.irrelevant D).map φ)
    {M : (Proj D).Modules} (hM : Framed M (Opens1 D) (ratios D)) :
    Framed ((Scheme.Modules.pullback (Proj.map φ hi)).obj M) (Opens1 A) (ratios A) := by
  have h : ∀ x : A 1, ∃ y : D 1, φ y.val = x.val := by
    intro x
    obtain ⟨y,hy⟩ := hφ x.val
    exact ⟨decompose D y 1, φ.map_directSumDecompose.trans
      (by rw [hy, decompose_of_mem_same A x.property])⟩
  choose r hr using h
  have e (x : A 1) : Proj.map φ hi ⁻¹ᵁ Opens1 D (r x) = Opens1 A x := by
    rw [Opens1, Proj.map_preimage_basicOpen, hr]
  apply pullFramed _ r hM e
  intro x y
  have aux (a b : D 1) (c d : A 1) (hc : φ a.val = c.val) (hd : φ b.val = d.val)
      (h : Opens1 A c ≤ Proj.map φ hi ⁻¹ᵁ Opens1 D a) :
      (Proj.map φ hi).appLE _ _ h (ratios D a b) = ratios A c d := by
    rcases c with ⟨_,hc'⟩
    rcases d with ⟨_,hd'⟩
    dsimp at hc hd
    subst_vars
    exact appLE_ratio φ hi a.property b.property
  exact aux _ _ _ _ (hr x) (hr y) _

private abbrev S0 (A : ℕ → AddSubgroup R) [GradedRing A] := Spec (CommRingCat.of (A 0))

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev topU (S : Scheme.{u}) [IsAffine S] : S.affineOpens := ⟨⊤, isAffineOpen_top _⟩

private theorem overTop (A : ℕ → AddSubgroup R) [GradedRing A]
    (B : RelativeProj.QCGradedAlgebra (S0 A))
    (G : RelativeProj.Gluing B (relativeProj _ B))
    (φ : B.grading ⊤ →+*ᵍ A)
    (hi : HomogeneousIdeal.irrelevant A ≤ (HomogeneousIdeal.irrelevant _).map φ)
    (hc : ∀ a : Γ(S0 A,⊤), φ (algebraMap Γ(S0 A,⊤) (B.ring ⊤) a) =
      ((Scheme.ΓSpecIso (CommRingCat.of (A 0))).hom a).val) :
    Proj.map φ hi ≫ G.ι.app (topU _) ≫ (relativeProj _ B).hom = Proj.toSpecZero A := by
  rw [← (G.isPullback _).w, RelativeProj.QCGradedAlgebra.chartBase, Category.assoc,
    ← IsAffineOpen.fromSpec, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]
  unfold ProjAffineBaseChange.structureMap
  rw [← Category.assoc, ← Category.assoc, map_toSpecZero]
  simp only [Category.assoc, ← Spec.map_comp]
  have he : CommRingCat.ofHom (ProjAffineBaseChange.scalarToZero (B.grading ⊤)) ≫
      CommRingCat.ofHom (mapZero φ) = (Scheme.ΓSpecIso (CommRingCat.of (A 0))).hom := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun a => Subtype.ext (hc a)
  rw [he]
  simp

open private pullTuple pullTuple_comp isomorphic_pullTuple pullSection_id from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

private def Represents {S : Scheme.{u}} (q : Tuple (projectiveSpace S n).left n) : Prop :=
  ∀ (T : Over S), Function.Bijective (fun f : T ⟶ projectiveSpace S n =>
    (pullTuple f.left q).toClass)

private theorem universal (S : Scheme.{u}) (n : ℕ) :
    ∃ (C : StandardCharts S n) (q : Tuple (projectiveSpace S n).left n),
      IsUniversal C q ∧ Represents q := by
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S n
  obtain ⟨q,e,hq,h,_,_⟩ := SchemeFoundations.RepresentableProjectivePoints.representability S n C
  refine ⟨C,q,hq,fun T => ?_⟩
  have he : ⇑(e T) = fun f : T ⟶ projectiveSpace S n => (pullTuple f.left q).toClass :=
    funext fun f => h T f _ ⟨Iso.refl _,fun i => rfl⟩
  exact he ▸ (e T).bijective

set_option maxHeartbeats 800000 in
private theorem standardEmbedding [Algebra.FiniteType (A 0) R] (hs : Standard A d) :
    ∃ (M : LineBundle (Proj V.gr)) (n : ℕ) (C : StandardCharts (S0 V.gr) n)
      (q : Tuple (projectiveSpace (S0 V.gr) n).left n)
      (i : Over.mk (Proj.toSpecZero V.gr) ⟶ projectiveSpace (S0 V.gr) n),
      Twist V.gr 1 M ∧ IsUniversal C q ∧ Represents q ∧ IsClosedImmersion i.left ∧
      Nonempty ((modulePullback i.left).obj q.line.val ≅ M.val) := by
  obtain ⟨n,s,hgen⟩ := generators V hs
  obtain ⟨C,q,hq,hr⟩ := universal (S0 V.gr) n
  have hq' := hq
  obtain ⟨G,_,T,e,_,a,_⟩ := hq'
  let B := polynomialAlgebra C
  let U := topU (S0 V.gr)
  let b := (Scheme.ΓSpecIso (CommRingCat.of (V.gr 0))).commRingCatIsoToRingEquiv
  let φ : B.grading ⊤ →+*ᵍ V.gr :=
    { toRingHom := (polynomial V b s).toRingHom
      map_mem := fun h => (polynomial V b s).map_mem h }
  have hφ : Function.Surjective φ := polySurj V b s hgen
  have hi := irrelevant_le_map_of_gradedSurjective φ hφ
  let j := Proj.map φ hi
  let k := G.ι.app U
  have : IsIso U.val.ι := inferInstanceAs (IsIso (Scheme.topIso (S0 V.gr)).hom)
  have : IsIso k := (G.isPullback U).isIso_snd_of_isIso
  have : IsClosedImmersion j := projMap_isClosedImmersion φ hφ hi
  let M₀ : LineBundle (relativeProj _ B).left :=
    ⟨ProjTwistingLine.twisting _ B,
      by
        let h := SchemeFoundations.LineBundles.pullbackLineBundle e.hom.left q.line
        intro x
        obtain ⟨W,hw,⟨u⟩⟩ := h.property x
        exact ⟨W,hw,⟨(Scheme.Modules.restrictFunctor W.ι).mapIso a.symm ≪≫ u⟩⟩⟩
  let M := pullbackLineBundle j (pullbackLineBundle k M₀)
  have hw : (j ≫ k ≫ e.hom.left) ≫ (projectiveSpace (S0 V.gr) n).hom = Proj.toSpecZero V.gr := by
    rw [Category.assoc, Category.assoc, Over.w]
    apply overTop V.gr B G φ hi
    intro x
    exact eval₂Hom_C ((algebraMap (V.gr 0) V.ring).comp b.toRingHom) (fun j => (s j).val) x
  let i : Over.mk (Proj.toSpecZero V.gr) ⟶ projectiveSpace (S0 V.gr) n := Over.homMk _ hw
  refine ⟨M,n,C,q,i,⟨?_,?_⟩,hq,hr,?_,⟨?_⟩⟩
  · have hc := Proj.iSup_basicOpen_eq_top' V.gr (fun i => (s i).val)
      (fun i => ⟨1,(s i).property⟩) hgen
    exact top_unique (hc.ge.trans (iSup_le fun i =>
      le_iSup (fun f : V.gr 1 => Proj.basicOpen V.gr f.val) (s i)))
  · exact quotientFrames φ hφ hi (polyFrames B G T U rfl)
  · change IsClosedImmersion (j ≫ k ≫ e.hom.left)
    infer_instance
  · exact (Scheme.Modules.pullbackComp j (k ≫ e.hom.left)).symm.app _ ≪≫
      (modulePullback j).mapIso ((Scheme.Modules.pullbackComp k e.hom.left).symm.app _ ≪≫
        (modulePullback k).mapIso a)

section
variable {S T X Y : Scheme.{u}}
private theorem classComp (p : X ⟶ Y) (q : Y ⟶ S) (s : Tuple S n) (t : Tuple Y n)
    (h : (pullTuple q s).toClass = t.toClass) :
    (pullTuple (p ≫ q) s).toClass = (pullTuple p t).toClass :=
  (Quotient.sound (pullTuple_comp p q s)).trans
    (Quotient.sound (isomorphic_pullTuple p (Quotient.exact h)))

private theorem transportId {q : Tuple (projectiveSpace S n).left n} (hq : Represents q)
    {t : Tuple (projectiveSpace T n).left n}
    (p : (projectiveSpace S n).left ⟶ (projectiveSpace T n).left)
    (r : (projectiveSpace T n).left ⟶ (projectiveSpace S n).left)
    (hp : (pullTuple p t).toClass = q.toClass)
    (hr : (pullTuple r q).toClass = t.toClass)
    (hw : (p ≫ r) ≫ (projectiveSpace S n).hom = (projectiveSpace S n).hom) :
    p ≫ r = 𝟙 _ := by
  let g : projectiveSpace S n ⟶ projectiveSpace S n := Over.homMk (p ≫ r) hw
  have h : g = 𝟙 _ := by
    apply (hq _).1
    refine ((classComp p r q t hr).trans hp).trans (Eq.symm ?_)
    exact Quotient.sound (show (pullTuple (𝟙 _) q).Isomorphic q from
      ⟨(Scheme.Modules.pullbackId _).app _, fun i => pullSection_id _⟩)
  exact congrArg (fun f => f.left) h

private theorem transportProjective {q : Tuple (projectiveSpace S n).left n} (hq : Represents q)
    {t : Tuple (projectiveSpace T n).left n} (ht : Represents t) (b : S ≅ T) :
    ∃ p : (projectiveSpace S n).left ≅ (projectiveSpace T n).left,
      p.hom ≫ (projectiveSpace T n).hom = (projectiveSpace S n).hom ≫ b.hom ∧
      Nonempty ((modulePullback p.hom).obj t.line.val ≅ q.line.val) := by
  obtain ⟨p,hp⟩ := (ht (Over.mk ((projectiveSpace S n).hom ≫ b.hom))).2 q.toClass
  obtain ⟨r,hr⟩ := (hq (Over.mk ((projectiveSpace T n).hom ≫ b.inv))).2 t.toClass
  have hpr : p.left ≫ r.left = 𝟙 _ := by
    apply transportId hq (t := t) _ _ hp hr
    rw [Category.assoc, Over.w r]
    change p.left ≫ (projectiveSpace T n).hom ≫ b.inv = _
    rw [← Category.assoc, Over.w p]
    simp
  have hrp : r.left ≫ p.left = 𝟙 _ := by
    apply transportId ht (t := q) _ _ hr hp
    rw [Category.assoc, Over.w p]
    change r.left ≫ (projectiveSpace S n).hom ≫ b.hom = _
    rw [← Category.assoc, Over.w r]
    simp
  obtain ⟨a,_⟩ : (pullTuple p.left t).Isomorphic q := Quotient.exact hp
  exact ⟨⟨_,_,hpr,hrp⟩,Over.w p,⟨a⟩⟩
end

private lemma whole {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    {U : Y.Opens} (h : j.opensRange = U) : ⊤ ≤ j ⁻¹ᵁ U := by
  subst U
  exact fun x _ => ⟨x,rfl⟩

private lemma normalizeChart (A : ℕ → AddSubgroup R) [GradedRing A] {x : R} {i : ℕ}
    (hx : x ∈ A i) (hi : 0 < i) (h : ⊤ ≤ Proj.awayι A x hx hi ⁻¹ᵁ Proj.basicOpen A x) :
    Proj.awayToSection A x ≫ (Proj.awayι A x hx hi).appLE _ ⊤ h =
      (Scheme.ΓSpecIso (CommRingCat.of (Away A x))).inv := by
  let U := Proj.basicOpen A x
  let b := Proj.basicOpenIsoSpec A x hx hi
  have hU : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    congr 1
  change Proj.awayToSection A x ≫ (b.inv ≫ U.ι).appLE U ⊤ _ = _
  have htop : b.inv.appLE ⊤ ⊤ (by simp) = b.inv.appTop := (b.inv.app_eq_appLE (U := ⊤)).symm
  rw [← Scheme.Hom.appLE_comp_appLE b.inv U.ι U ⊤ ⊤ U.ι_preimage_self.ge (by simp), hU, htop]
  have he := Proj.basicOpenToSpec_app_top A x
  change b.hom.appTop = _ at he
  have hb : b.inv.appTop ≫ b.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, b.hom_inv_id]
    exact Scheme.Hom.id_app _
  have : IsIso b.hom.appTop := inferInstanceAs (IsIso (b.hom.app ⊤))
  apply (cancel_mono b.hom.appTop).mp
  rw [Category.assoc, Category.assoc, hb, Category.comp_id, he]
  simp

private theorem sectionComparison {B : Type u} [CommRing B] {D : ℕ → AddSubgroup B}
    [GradedRing D] (p : Proj A ≅ Proj D) {x : R} {y : B} {i j : ℕ}
    (hx : x ∈ A i) (hi : 0 < i) (hy : y ∈ D j) (hj : 0 < j)
    (a : Away D y ≃+* Away A x)
    (h : Proj.awayι A x hx hi ≫ p.hom =
        Spec.map (CommRingCat.ofHom a.toRingHom) ≫ Proj.awayι D y hy hj) :
    ∃ e : p.hom ⁻¹ᵁ Proj.basicOpen D y = Proj.basicOpen A x,
      Proj.awayToSection D y ≫ p.hom.appLE _ _ e.ge =
        CommRingCat.ofHom a.toRingHom ≫ Proj.awayToSection A x := by
  let v := Proj.awayι A x hx hi
  let w := Proj.awayι D y hy hj
  let z := Scheme.Spec.mapIso a.toCommRingCatIso.op
  change v ≫ p.hom = z.hom ≫ w at h
  have hv : v.opensRange = Proj.basicOpen A x := Proj.opensRange_awayι ..
  have hw : w.opensRange = Proj.basicOpen D y := Proj.opensRange_awayι ..
  have e : p.hom ⁻¹ᵁ Proj.basicOpen D y = Proj.basicOpen A x := by
    have heq : (v ≫ p.hom).opensRange = (z.hom ≫ w).opensRange :=
      TopologicalSpace.Opens.ext (congrArg (fun m : Spec (CommRingCat.of (Away A x)) ⟶ Proj D => Set.range (fun t => m t)) h)
    rw [← hw, ← Scheme.Hom.opensRange_comp_of_isIso z.hom, ← heq,
      Scheme.Hom.opensRange_comp, p.hom.preimage_image_eq, hv]
  refine ⟨e,?_⟩
  have ha := normalizeChart A hx hi (whole v hv)
  have hb := normalizeChart D hy hj (whole w hw)
  let l := v.appLE _ _ (whole v hv)
  have he : (Proj.basicOpenIsoAway A x hx hi).hom ≫ l =
      (Scheme.ΓSpecIso (CommRingCat.of (Away A x))).inv := ha
  have hl : IsIso l := by
    rw [← Iso.eq_inv_comp] at he
    rw [he]
    infer_instance
  apply (cancel_mono l).mp
  have hh : p.hom.appLE _ _ e.ge ≫ l =
      w.appLE _ _ (whole w hw) ≫ z.hom.appTop := by
    dsimp only [l, Scheme.Hom.appTop]
    rw [Scheme.Hom.app_eq_appLE z.hom, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    congr 1
  rw [Category.assoc, hh, ← Category.assoc, hb, Category.assoc, show
    Proj.awayToSection A x ≫ l = _ from ha]
  exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom a.toRingHom)).symm

private def liftOne (x : A d) : V.gr 1 :=
  have h : x.val ∈ A (d * 1) := by simp
  ⟨⟨_,V.contains _ _ h⟩,h⟩

private abbrev coef (A : ℕ → AddSubgroup R) [GradedRing A] (d : ℕ) (x y : A d) :
    Γ(Proj A, Proj.basicOpen A x.val) :=
  Proj.awayToSection A x.val (Away.mk A x.property 1 y.val (by simp))

private theorem transportTwist (hd : 0 < d) (p : Proj A ≅ Proj V.gr) (hp : Compatible hd V p)
    (M : LineBundle (Proj V.gr)) (hM : Twist V.gr 1 M) :
    Twist A d (pullbackLineBundle p.hom M) := by
  have hh (x : A d) : ∃ e : p.hom ⁻¹ᵁ Opens1 V.gr (liftOne V x) = Proj.basicOpen A x.val,
      ∀ y : A d, p.hom.appLE _ _ e.ge (ratios V.gr (liftOne V x) (liftOne V y)) =
        coef A d x y := by
    let f := liftOne V x
    obtain ⟨a,ha,h⟩ := hp.2 1 Nat.one_pos f.val f.property
    obtain ⟨e,he⟩ := sectionComparison p (V.includeMem f.property)
      (Nat.mul_pos hd Nat.one_pos) f.property Nat.one_pos a h
    refine ⟨e, fun y => ?_⟩
    let g := liftOne V y
    have h₁ := ConcreteCategory.congr_hom he (ratio V.gr f.property g.property)
    change _ = Proj.awayToSection A x.val (a (Away.mk V.gr f.property 1 g.val _)) at h₁
    rw [ha] at h₁
    refine h₁.trans ?_
    apply congrArg (fun z : Away A x.val => Proj.awayToSection A x.val z)
    apply val_injective; rfl
  choose e he using hh
  constructor
  · have hc := p.hom.iSup_preimage_eq_top hM.1
    apply top_unique
    refine hc.ge.trans (iSup_le fun i => ?_)
    have hi : (i.val : R) ∈ A d := by simpa using V.includeMem i.property
    let x : A d := ⟨_,hi⟩
    exact (e x).le.trans (le_iSup (fun f : A d => Proj.basicOpen A f.val) x)
  · exact pullFramed p.hom (liftOne V) (M := M.val) (U := Opens1 V.gr) (a := ratios V.gr)
      (W := fun f : A d => Proj.basicOpen A f.val) (b := coef A d) hM.2 e he

set_option maxHeartbeats 800000 in
theorem embedding : Specs.GeoVolumeTwo.Veronese.embedding.{u} := by
  intro R _ A _ ht d hd hs V p hp
  obtain ⟨M,n,C,q,i,hM,hq,hr,hi,⟨a⟩⟩ := standardEmbedding V hs
  obtain ⟨b,_,hb⟩ := hp.1
  let c : S0 A ≅ S0 V.gr := Scheme.Spec.mapIso b.toCommRingCatIso.op
  have hbase : p.hom ≫ Proj.toSpecZero V.gr = Proj.toSpecZero A ≫ c.hom := hb
  obtain ⟨D,t,ht',hr'⟩ := universal (S0 A) n
  obtain ⟨r,hw,⟨u⟩⟩ := transportProjective hr hr' c.symm
  let j := p.hom ≫ i.left ≫ r.hom
  have hj : j ≫ (projectiveSpace (S0 A) n).hom = Proj.toSpecZero A := by
    unfold j
    rw [Category.assoc, Category.assoc, hw, ← Category.assoc i.left, Over.w i]
    change p.hom ≫ Proj.toSpecZero V.gr ≫ c.inv = _
    rw [← Category.assoc, hbase, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hclosed : IsClosedImmersion j := by unfold j; infer_instance
  refine ⟨⟨n,j,hclosed,hj⟩,pullbackLineBundle p.hom M,M,transportTwist V hd p hp M hM,hM,
    ⟨n,D,t,Over.homMk j hj,ht',hclosed,⟨?_⟩⟩,⟨n,C,q,i,hq,hi,⟨a⟩⟩,⟨Iso.refl _⟩⟩
  exact (Scheme.Modules.pullbackComp p.hom (i.left ≫ r.hom)).symm.app _ ≪≫
    (modulePullback p.hom).mapIso ((Scheme.Modules.pullbackComp i.left r.hom).symm.app _ ≪≫
      (modulePullback i.left).mapIso u ≪≫ a)

end GeoVolumeTwo.Veronese
