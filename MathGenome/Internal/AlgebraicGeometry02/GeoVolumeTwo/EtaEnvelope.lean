import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaEnvelope
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic

open Polynomial Matrix
noncomputable section
namespace GeoVolumeTwo.EtaEnvelope
variable {A B S T C D : Type*} [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [CommRing C] [CommRing D] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Filter

/-- A lifted multiplication matrix gives a monic relation, even when the
algebra is not flat. The chosen generating list includes the unit. -/
theorem relation (f : A →+* S) (M : Matrix ι ι A) (b : S) (v : ι → S)
    (one : ∃ i, v i = 1)
    (h : ∀ i, ∑ j, f (M i j) * v j = b * v i) :
    M.charpoly.Monic ∧ M.charpoly.eval₂ f b = 0 := by
  refine ⟨M.charpoly_monic, ?_⟩
  rw [← eval_map, ← charpoly_map, eval_charpoly]
  obtain ⟨i, hi⟩ := one
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (i := i) (v := v)
  · rw [sub_mulVec, sub_eq_zero, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
    exact funext fun j => (h j).symm
  · rw [hi]
    exact one_mem _

/-- The twisted relation under a change of trivialization, tested in
an arbitrary algebra (in particular the polynomial algebra). -/
theorem scaled_relation (M : Matrix ι ι A) (N : Matrix ι ι B)
    (f : A →+* C) (g : B →+* C) (u : C)
    (h : N.map g = u • M.map f) (x : C) :
    N.charpoly.eval₂ g (u * x) = u ^ Fintype.card ι * M.charpoly.eval₂ f x := by
  rw [← eval_map, ← eval_map, ← charpoly_map, ← charpoly_map,
    eval_charpoly, eval_charpoly, h, ← det_smul, smul_sub]
  congr 2
  ext i j
  by_cases e : i = j <;> simp [e]

section Localization
variable [Algebra B C] [Algebra T D]

theorem clear (t : B) [IsLocalization.Away t C] (x : C) :
    ∀ᶠ n : ℕ in atTop, ∃ y : B, algebraMap B C y = algebraMap B C t ^ n * x := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj t x
  apply eventually_atTop.mpr
  refine ⟨n, ?_⟩
  rintro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨a * t ^ k, by rw [map_mul, map_pow, ← ha, pow_add, mul_assoc, mul_comm x]⟩

theorem clearEq (t : T) [IsLocalization.Away t D] {x y : T}
    (h : algebraMap T D x = algebraMap T D y) :
    ∀ᶠ n : ℕ in atTop, t ^ n * x = t ^ n * y := by
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq t h
  apply eventually_atTop.mpr
  refine ⟨n, ?_⟩
  rintro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_add, mul_assoc, mul_assoc, hn]

omit [DecidableEq ι] in
/-- Extend a multiplication matrix from the overlap to the second chart,
increasing the twist once for the entries and again for the equations.
No injection into the localized algebra is needed. -/
theorem extendMatrix (g : B →+* T) (l : C →+* D)
    (compat : ∀ b, algebraMap T D (g b) = l (algebraMap B C b))
    (t : B) [IsLocalization.Away t C] [IsLocalization.Away (g t) D]
    (v : ι → T) (M : Matrix ι ι C) (x : D)
    (h : ∀ i, ∑ j, l (M i j) * algebraMap T D (v j) = x * algebraMap T D (v i)) :
    ∀ᶠ d : ℕ in atTop, ∃ (N : Matrix ι ι B) (y : T),
      N.map (algebraMap B C) = algebraMap B C t ^ d • M ∧
      algebraMap T D y = algebraMap T D (g t) ^ d * x ∧
      ∀ i, ∑ j, g (N i j) * v j = y * v i := by
  have en : ∀ᶠ n : ℕ in atTop, ∀ i j, ∃ a : B,
      algebraMap B C a = algebraMap B C t ^ n * M i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => clear t _
  obtain ⟨n, hn, b, hb⟩ := (en.and (clear (g t) x)).exists
  choose a ha using hn
  have eq : ∀ᶠ k : ℕ in atTop, ∀ i,
      g t ^ k * (∑ j, g (a i j) * v j) = g t ^ k * (b * v i) := by
    apply eventually_all.mpr
    intro i
    apply clearEq (D := D)
    simp only [map_sum, map_mul, compat, ha, hb, map_pow, mul_assoc, ← Finset.mul_sum, h]
  obtain ⟨k, hk⟩ := eventually_atTop.mp eq
  apply eventually_atTop.mpr
  refine ⟨n + k, ?_⟩
  intro d hd
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ d by omega)
  refine ⟨Matrix.of fun i j => t ^ r * a i j, g t ^ r * b, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, map_pow, ha, add_comm n r, pow_add, mul_assoc]
  · rw [map_mul, map_pow, hb, add_comm n r, pow_add, mul_assoc]
  · intro i
    simpa only [Matrix.of_apply, map_mul, map_pow, mul_assoc, ← Finset.mul_sum]
      using hk r (by omega) i
end Localization

section Charts
variable [Algebra A S] [Algebra B T] [Algebra A C] [Algebra B C]
  [Algebra S D] [Algebra T D]

/-- Coordinate and algebra restrictions to a common overlap. -/
structure Charts (A B S T C D : Type*) [CommRing A] [CommRing B] [CommRing S]
    [CommRing T] [CommRing C] [CommRing D] [Algebra A S] [Algebra B T]
    [Algebra A C] [Algebra B C] [Algebra S D] [Algebra T D] where
  s : A
  t : B
  l : C →+* D
  inverse : algebraMap A C s * algebraMap B C t = 1
  left : ∀ a, algebraMap S D (algebraMap A S a) = l (algebraMap A C a)
  right : ∀ b, algebraMap T D (algebraMap B T b) = l (algebraMap B C b)
  locA : IsLocalization.Away s C
  locB : IsLocalization.Away t C
  locS : IsLocalization.Away (algebraMap A S s) D
  locT : IsLocalization.Away (algebraMap B T t) D

variable (p : Charts A B S T C D)

def Charts.flip : Charts B A T S C D :=
  ⟨p.t, p.s, p.l, (mul_comm _ _).trans p.inverse, p.right, p.left,
    p.locB, p.locA, p.locT, p.locS⟩

def Charts.twisted (a : ℕ) (x : S) (y : T) : Prop :=
  algebraMap T D y = algebraMap T D (algebraMap B T p.t) ^ a * algebraMap S D x

theorem Charts.reverse {a : ℕ} {x : S} {y : T} (h : p.twisted a x y) :
    p.flip.twisted a y x := by
  change algebraMap S D x = algebraMap S D (algebraMap A S p.s) ^ a * algebraMap T D y
  rw [show algebraMap T D y = _ from h, ← mul_assoc, ← mul_pow, p.left, p.right,
    ← map_mul, p.inverse, map_one, one_pow, one_mul]

theorem Charts.extend (x : S) : ∀ᶠ a : ℕ in atTop, ∃ y : T, p.twisted a x y := by
  have := p.locT
  exact clear (algebraMap B T p.t) (algebraMap S D x)

omit [DecidableEq ι] in
theorem Charts.liftMatrix {a : ℕ} {v : ι → S} {w : ι → T}
    (hv : Submodule.span A (Set.range v) = ⊤)
    (hw : ∀ i, p.twisted a (v i) (w i)) (x : S) :
    ∀ᶠ d : ℕ in atTop, ∃ (y : T) (M : Matrix ι ι A) (N : Matrix ι ι B),
      p.twisted d x y ∧ N.map (algebraMap B C) = algebraMap B C p.t ^ d • M.map (algebraMap A C) ∧
      (∀ i, ∑ j, algebraMap A S (M i j) * v j = x * v i) ∧
      (∀ i, ∑ j, algebraMap B T (N i j) * w j = y * w i) := by
  have hex (i : ι) : ∃ c : ι → A, ∑ j, c j • v j = x * v i :=
    (Submodule.mem_span_range_iff_exists_fun A).mp (by rw [hv]; trivial)
  choose c hc using hex
  let M : Matrix ι ι A := Matrix.of c
  have hm (i : ι) : ∑ j, algebraMap A S (M i j) * v j = x * v i := by
    simpa only [M, Matrix.of_apply, Algebra.smul_def] using hc i
  have he (i : ι) : ∑ j, p.l (algebraMap A C (M i j)) * algebraMap T D (w j) =
      algebraMap S D x * algebraMap T D (w i) := by
    have eq := congrArg (algebraMap S D) (hm i)
    simp only [map_sum, map_mul, p.left] at eq
    unfold Charts.twisted at hw
    simp only [hw, mul_left_comm (p.l _) (algebraMap T D _ ^ a), ← Finset.mul_sum, eq,
      mul_left_comm (algebraMap S D x) (algebraMap T D _ ^ a)]
  have := p.locB
  have := p.locT
  filter_upwards [extendMatrix (algebraMap B T) p.l p.right p.t w
    (M.map (algebraMap A C)) (algebraMap S D x) he] with d hd
  obtain ⟨N, y, hn, hy, heq⟩ := hd
  exact ⟨y, M, N, hy, hn, hm, heq⟩

abbrev Index (m n : ℕ) := Option (Fin m) ⊕ Option (Fin n)

theorem pairedGenerators [Module.Finite A S] [Module.Finite B T]
    (P : ℕ → S → T → Prop)
    (h : ∀ x, ∀ᶠ a in atTop, ∃ y, P a x y)
    (k : ∀ y, ∀ᶠ a in atTop, ∃ x, P a x y) :
    ∃ (m n a : ℕ) (v : Index m n → S) (w : Index m n → T),
      Submodule.span A (Set.range v) = ⊤ ∧ Submodule.span B (Set.range w) = ⊤ ∧
      (∃ i, v i = 1) ∧ (∃ j, w j = 1) ∧ ∀ i, P a (v i) (w i) := by
  obtain ⟨m, u, hu⟩ := Module.Finite.exists_fin (R := A) (M := S)
  obtain ⟨n, z, hz⟩ := Module.Finite.exists_fin (R := B) (M := T)
  let U : Option (Fin m) → S := fun i => Option.elim i 1 u
  let Z : Option (Fin n) → T := fun i => Option.elim i 1 z
  have e : ∀ᶠ a in atTop, ∀ i, ∃ y, P a (U i) y := eventually_all.mpr fun i => h _
  have f : ∀ᶠ a in atTop, ∀ i, ∃ x, P a x (Z i) := eventually_all.mpr fun i => k _
  obtain ⟨a, ha, hb⟩ := (e.and f).exists
  choose V hV using ha
  choose W hW using hb
  refine ⟨m, n, a, Sum.elim U W, Sum.elim V Z, ?_, ?_,
    ⟨.inl none, rfl⟩, ⟨.inr none, rfl⟩, ?_⟩
  · apply top_unique
    rw [← hu]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨.inl (some i), rfl⟩)
  · apply top_unique
    rw [← hz]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨.inr (some i), rfl⟩)
  · rintro (i|i)
    · exact hV i
    · exact hW i

def Charts.hasRelation (d : ℕ) (x : S) (y : T) : Prop :=
  p.twisted d x y ∧ ∃ (m n : ℕ) (M : Matrix (Index m n) (Index m n) A)
    (N : Matrix (Index m n) (Index m n) B),
      N.map (algebraMap B C) = algebraMap B C p.t ^ d • M.map (algebraMap A C) ∧
      M.charpoly.Monic ∧ M.charpoly.eval₂ (algebraMap A S) x = 0 ∧
      N.charpoly.Monic ∧ N.charpoly.eval₂ (algebraMap B T) y = 0

theorem Charts.reverseRelation {d : ℕ} {x : S} {y : T}
    (h : p.hasRelation d x y) : p.flip.hasRelation d y x := by
  obtain ⟨ht, m, n, M, N, he, hm, hx, hn, hy⟩ := h
  refine ⟨p.reverse ht, m, n, N, M, ?_, hn, hy, hm, hx⟩
  change M.map _ = algebraMap A C p.s ^ d • N.map (algebraMap B C)
  rw [he, smul_smul, ← mul_pow, p.inverse, one_pow, one_smul]

variable [Module.Finite A S] [Module.Finite B T]

theorem Charts.relations (x : S) : ∀ᶠ d in atTop, ∃ y, p.hasRelation d x y := by
  obtain ⟨m, n, a, v, w, hv, hw, h1, h2, ht⟩ :=
    pairedGenerators (A := A) (B := B) p.twisted p.extend (fun y => by
      filter_upwards [p.flip.extend y] with a ha
      obtain ⟨x, hx⟩ := ha
      exact ⟨x, p.flip.reverse hx⟩)
  filter_upwards [p.liftMatrix hv ht x] with d hd
  obtain ⟨y, M, N, h, e, hm, hn⟩ := hd
  exact ⟨y, h, m, n, M, N, e, M.charpoly_monic,
    (relation _ M x v h1 hm).2, relation _ N y w h2 hn⟩

theorem Charts.generators :
    ∃ (m n d : ℕ) (v : Index m n → S) (w : Index m n → T),
      Submodule.span A (Set.range v) = ⊤ ∧ Submodule.span B (Set.range w) = ⊤ ∧
      (∃ i, v i = 1) ∧ (∃ j, w j = 1) ∧ ∀ i, p.hasRelation d (v i) (w i) := by
  apply pairedGenerators p.hasRelation p.relations
  intro y
  filter_upwards [p.flip.relations y] with d hd
  obtain ⟨x, hx⟩ := hd
  exact ⟨x, p.flip.reverseRelation hx⟩
end Charts

universe u
section Independent
variable {R E : Type u} [CommRing R] [CommRing E] [Algebra R E]
  {J : Type*} {q : J → R[X]} {s : Finset J} {z : J → E}

/-- Universal property of the equations indexed by s. -/
structure Presents (q : J → R[X]) (s : Finset J) (z : J → E) : Prop where
  roots : ∀ i ∈ s, (q i).eval₂ (algebraMap R E) (z i) = 0
  lift : ∀ {F : Type u} [CommRing F] (f : R →+* F) (x : J → F),
    (∀ i ∈ s, (q i).eval₂ f (x i) = 0) →
    ∃ g : E →+* F, g.comp (algebraMap R E) = f ∧ ∀ i ∈ s, g (z i) = x i
  unique : ∀ {F : Type u} [CommRing F] (f g : E →+* F),
    f.comp (algebraMap R E) = g.comp (algebraMap R E) →
    (∀ i ∈ s, f (z i) = g (z i)) → f = g

open AdjoinRoot in
theorem Presents.insert [DecidableEq J] (H : Presents q s z) {j : J} (hj : j ∉ s) :
    let p := (q j).map (algebraMap R E)
    Presents q (insert j s) (fun i => if i = j then root p else of p (z i)) := by
  intro p
  have eq : algebraMap R (AdjoinRoot p) = (of p).comp (algebraMap R E) :=
    IsScalarTower.algebraMap_eq R E _
  constructor
  · intro i hi
    rw [eq]
    split
    · next e =>
        subst i
        rw [← eval₂_map]
        exact eval₂_root p
    · next e =>
        rw [← hom_eval₂, H.roots i ((Finset.mem_insert.mp hi).resolve_left e), map_zero]
  · intro F _ f x hx
    obtain ⟨g, hg, gz⟩ := H.lift f x (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have h : p.eval₂ g (x j) = 0 := by
      unfold p
      rw [eval₂_map, hg]
      exact hx j (Finset.mem_insert_self ..)
    refine ⟨AdjoinRoot.lift g (x j) h, ?_, ?_⟩
    · rw [eq, ← RingHom.comp_assoc, lift_comp_of, hg]
    · intro i hi
      split
      · next e => subst i; exact lift_root h
      · next e =>
          rw [lift_of]
          exact gz i ((Finset.mem_insert.mp hi).resolve_left e)
  · intro F _ f g h hfg
    apply AdjoinRoot.ringHom_ext
    · apply H.unique
      · rw [eq, ← RingHom.comp_assoc, ← RingHom.comp_assoc] at h
        exact h
      · intro i hi
        have ne : i ≠ j := fun e => hj (e ▸ hi)
        simpa only [ite_eq_right ne, RingHom.comp_apply] using hfg i (Finset.mem_insert_of_mem hi)
    · simpa using hfg j (Finset.mem_insert_self ..)

theorem independentRoots (q : J → R[X]) (hq : ∀ i, (q i).Monic) (s : Finset J) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E) (z : J → E),
      Module.Finite R E ∧ Module.Free R E ∧ Presents q s z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨R, inferInstance, inferInstance, fun _ => 0, inferInstance, inferInstance, ?_⟩
    constructor
    · simp
    · intro F _ f x _
      exact ⟨f, rfl, by simp⟩
    · intro F _ f g h _
      exact h
  | @insert j s hj ih =>
    obtain ⟨E, _, _, z, _, _, H⟩ := ih
    let p := (q j).map (algebraMap R E)
    have hp : p.Monic := (hq j).map _
    have := hp.finite_adjoinRoot
    have := hp.free_adjoinRoot
    exact ⟨AdjoinRoot p, inferInstance, inferInstance, _,
      Module.Finite.trans E _, Module.Free.trans (S := E), H.insert hj⟩
end Independent

section Independent
variable {R E F L : Type u} [CommRing R] [CommRing E] [CommRing F] [CommRing L]
  [Algebra R E] {J : Type*} {q : J → R[X]} {s : Finset J} {z : J → E}

theorem Presents.surjection [Fintype J] [Algebra R F] (H : Presents q Finset.univ z)
    (v : J → F) (hv : Submodule.span R (Set.range v) = ⊤)
    (hx : ∀ i, (q i).eval₂ (algebraMap R F) (v i) = 0) :
    ∃ g : E →+* F, g.comp (algebraMap R E) = algebraMap R F ∧
      (∀ i, g (z i) = v i) ∧ Function.Surjective g := by
  obtain ⟨g, hg, he⟩ := H.lift (algebraMap R F) v fun i _ => hx i
  let φ : E →ₐ[R] F := { g with commutes' := DFunLike.congr_fun hg }
  refine ⟨g, hg, fun i => he i (Finset.mem_univ _), ?_⟩
  have le : Submodule.span R (Set.range v) ≤ φ.toLinearMap.range :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => ⟨z i, he i (Finset.mem_univ _)⟩)
  rw [hv] at le
  exact fun x => le (Submodule.mem_top (x := x))

open IsLocalization.Away in
theorem Presents.localize [Algebra R F] [Algebra E L] [Algebra F L]
    (t : R) [IsLocalization.Away t F] [IsLocalization.Away (algebraMap R E t) L]
    (hc : (algebraMap F L).comp (algebraMap R F) =
      (algebraMap E L).comp (algebraMap R E))
    (H : Presents q s z) :
    Presents (fun i => (q i).map (algebraMap R F)) s (fun i => algebraMap E L (z i)) := by
  constructor
  · intro i hi
    rw [eval₂_map, hc, ← hom_eval₂, H.roots i hi, map_zero]
  · intro K _ f x hx
    simp only [eval₂_map] at hx
    obtain ⟨g, hg, he⟩ := H.lift _ x hx
    have hu : IsUnit (g (algebraMap R E t)) := by
      rw [← RingHom.comp_apply, hg, RingHom.comp_apply]
      exact (algebraMap_isUnit t).map f
    let b : L →+* K := IsLocalization.Away.lift _ hu
    refine ⟨b, ?_, fun i hi => (lift_eq _ hu (z i)).trans (he i hi)⟩
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    rw [RingHom.comp_assoc, hc, ← RingHom.comp_assoc, show b.comp (algebraMap E L) = g from
      lift_comp _ hu, hg]
  · intro K _ f g he h
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R E t))
    apply H.unique
    · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← hc, ← RingHom.comp_assoc,
        ← RingHom.comp_assoc, he]
    · exact h
end Independent

section Overlap
variable {R E F K : Type u} [CommRing R] [CommRing E] [CommRing F] [CommRing K]
  [Algebra R E] [Algebra R F] {J : Type*} {q r : J → R[X]} {s : Finset J}
  {z : J → E} {w : J → F}

/-- Change of variables on the overlap. -/
theorem Presents.transition (H : Presents q s z) (G : Presents r s w)
    (a b : R) (hab : a * b = 1)
    (ha : ∀ i ∈ s, (r i).eval₂ (algebraMap R E) (algebraMap R E a * z i) = 0)
    (hb : ∀ i ∈ s, (q i).eval₂ (algebraMap R F) (algebraMap R F b * w i) = 0) :
    ∃ e : F ≃ₐ[R] E, ∀ i ∈ s, e (w i) = algebraMap R E a * z i := by
  obtain ⟨f, hf, hfw⟩ := G.lift (algebraMap R E) _ ha
  obtain ⟨g, hg, hgz⟩ := H.lift (algebraMap R F) _ hb
  have gf : g.comp f = RingHom.id F := by
    apply G.unique
    · rw [RingHom.comp_assoc, hf, hg, RingHom.id_comp]
    · intro i hi
      rw [RingHom.comp_apply, hfw i hi, map_mul, ← RingHom.comp_apply, hg, hgz i hi,
        ← mul_assoc, ← map_mul, hab, map_one, one_mul, RingHom.id_apply]
  have fg : f.comp g = RingHom.id E := by
    apply H.unique
    · rw [RingHom.comp_assoc, hg, hf, RingHom.id_comp]
    · intro i hi
      rw [RingHom.comp_apply, hgz i hi, map_mul, ← RingHom.comp_apply, hf, hfw i hi,
        ← mul_assoc, ← map_mul, mul_comm b a, hab, map_one, one_mul, RingHom.id_apply]
  exact ⟨{ f with invFun := g, left_inv := DFunLike.congr_fun gf,
                   right_inv := DFunLike.congr_fun fg, commutes' := DFunLike.congr_fun hf }, hfw⟩

theorem Presents.compatible (G : Presents r s w)
    (a : R) (e : F ≃ₐ[R] E) (he : ∀ i ∈ s, e (w i) = algebraMap R E a * z i)
    (f : E →+* K) (g : F →+* K)
    (hc : f.comp (algebraMap R E) = g.comp (algebraMap R F))
    (hw : ∀ i ∈ s, g (w i) = f (algebraMap R E a) * f (z i)) :
    f.comp e.toAlgHom.toRingHom = g := by
  apply G.unique
  · rw [RingHom.comp_assoc, show e.toAlgHom.toRingHom.comp (algebraMap R F) =
        algebraMap R E from RingHom.ext e.commutes, hc]
  · intro i hi
    change f (e (w i)) = _
    rw [he i hi, map_mul, hw i hi]
end Overlap

theorem overlapRoot {R : Type*} [CommRing R] (M : Matrix ι ι A) (N : Matrix ι ι B)
    (f : A →+* C) (g : B →+* C) (u : C) (h : N.map g = u • M.map f)
    (l : C →+* R) (x : R) (hx : (M.charpoly.map f).eval₂ l x = 0) :
    (N.charpoly.map g).eval₂ l (l u * x) = 0 := by
  rw [eval₂_map] at hx ⊢
  have eq : N.map (l.comp g) = l u • M.map (l.comp f) := by
    ext i j
    have e := congrArg l (congrArg (fun P : Matrix ι ι C => P i j) h)
    simpa only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      RingHom.comp_apply] using e
  rw [scaled_relation M N _ _ _ eq, hx, mul_zero]

section Cover
variable {R S C D : Type u} [CommRing R] [CommRing S] [CommRing C] [CommRing D]
  [Algebra R S] [Algebra R C] [Algebra S D]

/-- The finite free cover on one chart, together with its restriction and
its quotient maps on the chart and overlap. -/
structure Cover (R S C D : Type u) [CommRing R] [CommRing S] [CommRing C] [CommRing D]
    [Algebra R S] [Algebra R C] [Algebra S D] (t : R) (l : C →+* D) where
  E : Type u
  [ringE : CommRing E]
  [algE : Algebra R E]
  finite : Module.Finite R E
  free : Module.Free R E
  L : Type u
  [ringL : CommRing L]
  [res : Algebra E L]
  [algL : Algebra C L]
  loc : IsLocalization.Away (algebraMap R E t) L
  square : (algebraMap C L).comp (algebraMap R C) =
    (algebraMap E L).comp (algebraMap R E)
  π : E →+* S
  surj : Function.Surjective π
  over : π.comp (algebraMap R E) = algebraMap R S
  ρ : L →+* D
  restrict : ρ.comp (algebraMap E L) = (algebraMap S D).comp π
  base : ρ.comp (algebraMap C L) = l

attribute [instance] Cover.ringE Cover.ringL Cover.algE Cover.res Cover.algL

open IsLocalization.Away in
theorem makeCover (t : R) (l : C →+* D)
    [IsLocalization.Away t C] [IsLocalization.Away (algebraMap R S t) D]
    (hl : ∀ a, algebraMap S D (algebraMap R S a) = l (algebraMap R C a))
    {J : Type*} [Fintype J] (q : J → R[X]) (hq : ∀ i, (q i).Monic)
    (v : J → S) (hv : Submodule.span R (Set.range v) = ⊤)
    (hx : ∀ i, (q i).eval₂ (algebraMap R S) (v i) = 0) :
    ∃ (U : Cover R S C D t l) (z : J → U.L),
      Presents (fun i => (q i).map (algebraMap R C)) Finset.univ z ∧
      ∀ i, U.ρ (z i) = algebraMap S D (v i) := by
  obtain ⟨E, _, _, w, fin, free, H⟩ := independentRoots q hq Finset.univ
  obtain ⟨g, hg, hw, hs⟩ := H.surjection v hv hx
  let L := Localization.Away (algebraMap R E t)
  let f := (algebraMap E L).comp (algebraMap R E)
  have hu : IsUnit (f t) := algebraMap_isUnit (algebraMap R E t)
  let : Algebra C L := (IsLocalization.Away.lift (S := C) t hu).toAlgebra
  have square : (algebraMap C L).comp (algebraMap R C) = f := lift_comp t hu
  let b := (algebraMap S D).comp g
  have hb : IsUnit (b (algebraMap R E t)) := by
    rw [← RingHom.comp_apply, show b.comp (algebraMap R E) =
      (algebraMap S D).comp (algebraMap R S) by unfold b; rw [RingHom.comp_assoc, hg]]
    exact algebraMap_isUnit _
  let r : L →+* D := IsLocalization.Away.lift _ hb
  have hr : r.comp (algebraMap E L) = b := lift_comp _ hb
  have base : r.comp (algebraMap C L) = l := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    rw [RingHom.comp_assoc, square]
    unfold f
    rw [← RingHom.comp_assoc, hr]
    unfold b
    rw [RingHom.comp_assoc, hg]
    exact RingHom.ext hl
  refine ⟨⟨E, fin, free, L, inferInstance, square, g, hs, hg, r, hr, base⟩,
    fun i => algebraMap E L (w i), H.localize t square, ?_⟩
  intro i
  change r (algebraMap E L (w i)) = _
  rw [← RingHom.comp_apply, hr, RingHom.comp_apply, hw]
end Cover

section AlgebraicEnvelope
variable {A B S T C D : Type u} [CommRing A] [CommRing B] [CommRing S] [CommRing T]
  [CommRing C] [CommRing D] [Algebra A S] [Algebra B T] [Algebra A C] [Algebra B C]
  [Algebra S D] [Algebra T D] [Module.Finite A S] [Module.Finite B T]

/-- The algebraic form of the envelope on two principal charts. The
isomorphism on the overlap respects both the base and the quotient. -/
theorem Charts.envelope (p : Charts A B S T C D) :
    ∃ (U : Cover A S C D p.s p.l) (V : Cover B T C D p.t p.l) (e : V.L ≃ₐ[C] U.L),
      U.ρ.comp e.toAlgHom.toRingHom = V.ρ := by
  classical
  obtain ⟨m, n, d, v, w, hv, hw, _, _, h⟩ := p.generators
  have ht (i) := (h i).1
  choose j k M N he hm hx hn hy using fun i => (h i).2
  have := p.locA
  have := p.locB
  have := p.locS
  have := p.locT
  obtain ⟨U, z, H, hz⟩ := makeCover p.s p.l p.left (fun i => (M i).charpoly) hm v hv hx
  obtain ⟨V, y, G, hy'⟩ := makeCover p.t p.l p.right (fun i => (N i).charpoly) hn w hw hy
  let a := algebraMap B C p.t ^ d
  let b := algebraMap A C p.s ^ d
  have hba : b * a = 1 := by unfold a b; rw [← mul_pow, p.inverse, one_pow]
  have he' (i) : (M i).map (algebraMap A C) = b • (N i).map (algebraMap B C) := by
    rw [he, smul_smul, hba, one_smul]
  obtain ⟨e, heq⟩ := H.transition G a b ((mul_comm _ _).trans hba)
    (fun i hi => overlapRoot (M i) (N i) _ _ a (he i) _ _ (H.roots i hi))
    (fun i hi => overlapRoot (N i) (M i) _ _ b (he' i) _ _ (G.roots i hi))
  refine ⟨U, V, e, G.compatible a e heq U.ρ V.ρ (U.base.trans V.base.symm) ?_⟩
  intro i _
  rw [hy', hz, ← RingHom.comp_apply, U.base]
  unfold a
  rw [map_pow, ← p.right]
  exact ht i
end AlgebraicEnvelope
end GeoVolumeTwo.EtaEnvelope

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.RelativeProjectiveSpace
open private isPushout_of_openCover_pair from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
namespace GeoVolumeTwo.EtaEnvelope
open SchemeFoundations.RelativeProjectiveSpace
set_option backward.isDefEq.respectTransparency false

variable {X Y Z U V W : Scheme.{u}}

/-- Glue two opens, retaining the maps and pointwise cover. -/
theorem glue (a : W ⟶ U) (b : W ⟶ V) [IsOpenImmersion a] [IsOpenImmersion b]
    (l : U ⟶ X) (r : V ⟶ X) (eq : a ≫ l = b ≫ r) :
    ∃ (Z : Scheme.{u}) (i : U ⟶ Z) (j : V ⟶ Z) (p : Z ⟶ X),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ a ≫ i = b ≫ j ∧
      i ≫ p = l ∧ j ≫ p = r ∧ ∀ z : Z, z ∈ Set.range i ∨ z ∈ Set.range j := by
  let O : Bool → Scheme.{u} | false => U | true => V
  let m : (c : Bool) → W ⟶ O c | false => a | true => b
  let n : (c : Bool) → O c ⟶ X | false => l | true => r
  let F := WidePushoutShape.wideSpan W O m
  have ho : ∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f) := by
    intro i j f
    cases f with
    | id => simp; infer_instance
    | init c => cases c
                · exact ‹IsOpenImmersion a›
                · exact ‹IsOpenImmersion b›
  have : HasWidePushout W O m := inferInstanceAs (HasColimit F)
  let p := WidePushout.desc (arrows := m) (a ≫ l) n (by rintro (_ | _); exact rfl; exact eq.symm)
  refine ⟨widePushout W O m, WidePushout.ι m false, WidePushout.ι m true, p,
    inferInstanceAs (IsOpenImmersion (colimit.ι F (.some false))),
    inferInstanceAs (IsOpenImmersion (colimit.ι F (.some true))), ?_, ?_, ?_, ?_⟩
  · exact (colimit.w F (.init false)).trans (colimit.w F (.init true)).symm
  · exact WidePushout.ι_desc m _ n _ false
  · exact WidePushout.ι_desc m _ n _ true
  · intro z
    obtain ⟨c, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F z
    rcases c with _ | (_ | _)
    · left
      exact ⟨a x, congrArg (fun f : W ⟶ colimit F => f x) (colimit.w F (.init false))⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩


theorem localProperty (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (f : Y ⟶ X)
    (h : ∀ x : X, ∃ (A B : Scheme.{u}) (i : A ⟶ X) (j : B ⟶ Y) (g : B ⟶ A),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ j ≫ f = g ≫ i ∧ x ∈ Set.range i ∧
      (∀ y : Y, f y ∈ Set.range i → y ∈ Set.range j) ∧ P g) : P f := by
  choose A B i j g hi hj he hx hr hg using h
  let c : X.OpenCover := Scheme.Cover.mkOfCovers X A i (fun x => ⟨x, hx x⟩) hi
  apply IsZariskiLocalAtTarget.of_openCover c
  intro x
  have pb : IsPullback (j x) (g x) f (i x) := by
    apply IsPullback.of_isLimit' ⟨he x⟩
    apply PullbackCone.isLimitAux'
    intro s
    have sub : Set.range s.fst ⊆ Set.range (j x) := by
      rintro _ ⟨y, rfl⟩
      exact hr x _ ⟨s.snd y, congrArg (fun m : s.pt ⟶ X => m y) s.condition.symm⟩
    refine ⟨IsOpenImmersion.lift (j x) s.fst sub, IsOpenImmersion.lift_fac _ _ _, ?_, ?_⟩
    · change _ ≫ g x = _
      rw [← cancel_mono (i x), Category.assoc, ← he, ← Category.assoc,
        IsOpenImmersion.lift_fac, s.condition]
    · intro m hm _
      exact (cancel_mono (j x)).mp (hm.trans (IsOpenImmersion.lift_fac _ _ sub).symm)
  change P (pullback.snd f (i x))
  exact (P.arrow_mk_iso_iff (Arrow.isoMk pb.isoPullback (Iso.refl _) (by simp))).mp (hg x)

theorem finiteFreeSpec {R E : Type u} [CommRing R] [CommRing E] [Algebra R E]
    [Module.Finite R E] [Module.Free R E] :
    let g := Spec.map (CommRingCat.ofHom (algebraMap R E))
    IsFinite g ∧ Flat g ∧ LocallyOfFinitePresentation g := by
  dsimp only
  rw [IsFinite.SpecMap_iff, Flat.SpecMap_iff, LocallyOfFinitePresentation.SpecMap_iff]
  have := Module.finitePresentation_of_projective R E
  exact ⟨RingHom.finite_algebraMap.mpr (inferInstanceAs (Module.Finite R E)),
    RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat R E)),
    RingHom.finitePresentation_algebraMap.mpr (inferInstanceAs (Algebra.FinitePresentation R E))⟩

def Good {Y X : Scheme.{u}} (f : Y ⟶ X) :=
  IsFinite f ∧ Flat f ∧ LocallyOfFinitePresentation f

theorem assemble (f : Y ⟶ X) {L R : X.Opens} (hl : IsAffineOpen L) (hr : IsAffineOpen R)
    (cover : ∀ x : X, x ∈ L ∨ x ∈ R)
    (a : W ⟶ U) (b : W ⟶ V) [IsOpenImmersion a] [IsOpenImmersion b]
    (l : U ⟶ Spec Γ(X,L)) (r : V ⟶ Spec Γ(X,R)) (gl : Good l) (gr : Good r)
    (eq : a ≫ l ≫ hl.fromSpec = b ≫ r ≫ hr.fromSpec)
    (ha : ∀ x : U, hl.fromSpec (l x) ∈ R → x ∈ Set.range a)
    (hb : ∀ x : V, hr.fromSpec (r x) ∈ L → x ∈ Set.range b)
    (c : (f ⁻¹ᵁ L).toScheme ⟶ U) (d : (f ⁻¹ᵁ R).toScheme ⟶ V)
    (hc : IsClosedImmersion c) (hd : IsClosedImmersion d)
    (hcl : c ≫ l ≫ hl.fromSpec = (f ⁻¹ᵁ L).ι ≫ f)
    (hdr : d ≫ r ≫ hr.fromSpec = (f ⁻¹ᵁ R).ι ≫ f)
    (k : (f ⁻¹ᵁ L ⊓ f ⁻¹ᵁ R).toScheme ⟶ W)
    (ka : k ≫ a = Y.homOfLE inf_le_left ≫ c)
    (kb : k ≫ b = Y.homOfLE inf_le_right ≫ d) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ X) (q : Y ⟶ Z), q ≫ p = f ∧ IsClosedImmersion q ∧ Good p := by
  obtain ⟨Z, i, j, p, hi, hj, hab, il, jr, cov⟩ := glue a b _ _ eq
  have left (z : Z) : p z ∈ L ↔ z ∈ Set.range i := by
    constructor
    · intro h
      rcases cov z with hz | ⟨y, rfl⟩
      · exact hz
      rw [← Scheme.Hom.comp_apply, jr] at h
      obtain ⟨w, rfl⟩ := hb y h
      exact ⟨a w, congrArg (fun g : W ⟶ Z => g w) hab⟩
    · rintro ⟨x, rfl⟩
      rw [← Scheme.Hom.comp_apply, il, ← SetLike.mem_coe, ← hl.range_fromSpec]
      exact ⟨l x, rfl⟩
  have right (z : Z) : p z ∈ R ↔ z ∈ Set.range j := by
    constructor
    · intro h
      rcases cov z with ⟨x, rfl⟩ | hz
      · rw [← Scheme.Hom.comp_apply, il] at h
        obtain ⟨w, rfl⟩ := ha x h
        exact ⟨b w, congrArg (fun g : W ⟶ Z => g w) hab.symm⟩
      exact hz
    · rintro ⟨x, rfl⟩
      rw [← Scheme.Hom.comp_apply, jr, ← SetLike.mem_coe, ← hr.range_fromSpec]
      exact ⟨r x, rfl⟩
  have hp (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
      (pl : P l) (pr : P r) : P p := by
    apply localProperty
    intro x
    rcases cover x with h | h
    · rw [← SetLike.mem_coe, ← hl.range_fromSpec] at h
      exact ⟨_, _, hl.fromSpec, i, l, inferInstance, hi, il, h,
        fun z hz => (left z).mp (by rw [hl.range_fromSpec] at hz; exact hz), pl⟩
    · rw [← SetLike.mem_coe, ← hr.range_fromSpec] at h
      exact ⟨_, _, hr.fromSpec, j, r, inferInstance, hj, jr, h,
        fun z hz => (right z).mp (by rw [hr.range_fromSpec] at hz; exact hz), pr⟩
  have po := isPushout_of_openCover_pair (isPullback_opens_inf (f ⁻¹ᵁ L) (f ⁻¹ᵁ R))
    (fun y => by rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact cover (f y))
  have e : Y.homOfLE (inf_le_left : f ⁻¹ᵁ L ⊓ f ⁻¹ᵁ R ≤ _) ≫ c ≫ i =
      Y.homOfLE inf_le_right ≫ d ≫ j := by
    rw [← Category.assoc, ← ka, Category.assoc, hab, ← Category.assoc, kb, Category.assoc]
  let q := po.desc (c ≫ i) (d ≫ j) e
  have ql : (f ⁻¹ᵁ L).ι ≫ q = c ≫ i := po.inl_desc _ _ _
  have qr : (f ⁻¹ᵁ R).ι ≫ q = d ≫ j := po.inr_desc _ _ _
  have hq : q ≫ p = f := by
    apply po.hom_ext
    · rw [← Category.assoc, ql, Category.assoc, il, hcl]
    · rw [← Category.assoc, qr, Category.assoc, jr, hdr]
  refine ⟨Z, p, q, hq, localProperty @IsClosedImmersion q ?_,
    hp @IsFinite gl.1 gr.1, hp @Flat gl.2.1 gr.2.1,
    hp @LocallyOfFinitePresentation gl.2.2 gr.2.2⟩
  intro z
  rcases cov z with h | h
  · refine ⟨_, _, i, (f ⁻¹ᵁ L).ι, c, hi, inferInstance, ql, h, ?_, hc⟩
    intro y hy
    rw [Scheme.Opens.range_ι]
    change f y ∈ L
    rw [← hq]
    exact (left _).mpr hy
  · refine ⟨_, _, j, (f ⁻¹ᵁ R).ι, d, hj, inferInstance, qr, h, ?_, hd⟩
    intro y hy
    rw [Scheme.Opens.range_ι]
    change f y ∈ R
    rw [← hq]
    exact (right _).mpr hy

abbrev chartCover (f : Y ⟶ X) {L I : X.Opens} (le : I ≤ L) (s : Γ(X, L)) :=
  letI := (f.app L).hom.toAlgebra
  letI := (X.presheaf.map (homOfLE le).op).hom.toAlgebra
  letI := (Y.presheaf.map (homOfLE (f.preimage_mono le)).op).hom.toAlgebra
  Cover Γ(X, L) Γ(Y, f ⁻¹ᵁ L) Γ(X, I) Γ(Y, f ⁻¹ᵁ I) s (f.app I).hom

abbrev specMap {A B : Type u} [CommRing A] [CommRing B] (g : A →+* B) :=
  Spec.map (CommRingCat.ofHom g)

theorem specComp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (g : A →+* B) (h : B →+* C) : specMap h ≫ specMap g = specMap (h.comp g) :=
  (Spec.map_comp _ _).symm

theorem chartMaps (f : Y ⟶ X) [IsFinite f] {L I : X.Opens} (le : I ≤ L)
    (hl : IsAffineOpen L) (hi : IsAffineOpen I) (s : Γ(X, L)) (hs : I = X.basicOpen s)
    (D : chartCover f le s) :
    letI := (f.app L).hom.toAlgebra
    letI := (X.presheaf.map (homOfLE le).op).hom.toAlgebra
    letI := (Y.presheaf.map (homOfLE (f.preimage_mono le)).op).hom.toAlgebra
    ∃ (a : Spec (CommRingCat.of D.L) ⟶ Spec (CommRingCat.of D.E))
      (l : Spec (CommRingCat.of D.E) ⟶ Spec Γ(X,L))
      (c : (f ⁻¹ᵁ L).toScheme ⟶ Spec (CommRingCat.of D.E)),
      IsOpenImmersion a ∧ Good l ∧ IsClosedImmersion c ∧
      a ≫ l ≫ hl.fromSpec = specMap (algebraMap Γ(X,I) D.L) ≫ hi.fromSpec ∧
      (∀ x, hl.fromSpec (l x) ∈ I → x ∈ Set.range a) ∧
      c ≫ l ≫ hl.fromSpec = (f ⁻¹ᵁ L).ι ≫ f ∧
      (f ⁻¹ᵁ I).toSpecΓ ≫ specMap D.ρ ≫ a = Y.homOfLE (f.preimage_mono le) ≫ c := by
  let := (f.app L).hom.toAlgebra
  let := (X.presheaf.map (homOfLE le).op).hom.toAlgebra
  let := (Y.presheaf.map (homOfLE (f.preimage_mono le)).op).hom.toAlgebra
  have := D.loc
  have := D.free
  have := D.finite
  let a := specMap (algebraMap D.E D.L)
  let l := specMap (algebraMap Γ(X,L) D.E)
  let c := (f ⁻¹ᵁ L).toSpecΓ ≫ specMap D.π
  refine ⟨a, l, c, IsOpenImmersion.of_isLocalization (algebraMap Γ(X,L) D.E s),
    finiteFreeSpec, ?_, ?_, ?_, ?_, ?_⟩
  · have : IsClosedImmersion (specMap D.π) := IsClosedImmersion.spec_of_surjective _ D.surj
    have : IsIso (f ⁻¹ᵁ L).toSpecΓ := inferInstanceAs (IsIso (hl.preimage f).isoSpec.hom)
    unfold c
    infer_instance
  · unfold a l
    rw [← Category.assoc, specComp, ← D.square, ← specComp, Category.assoc]
    exact congrArg (fun g => specMap (algebraMap Γ(X,I) D.L) ≫ g)
      (hl.map_fromSpec hi (homOfLE le).op)
  · intro x h
    have hh : l x ∈ hl.fromSpec ⁻¹ᵁ X.basicOpen s := hs.le h
    rw [hl.fromSpec_preimage_basicOpen] at hh
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap D.E D.L))
    rw [PrimeSpectrum.localization_away_comap_range D.L (algebraMap Γ(X,L) D.E s)]
    exact hh
  · unfold c l
    rw [Category.assoc, ← Category.assoc (specMap D.π), specComp, D.over]
    change _ ≫ Spec.map (f.app L) ≫ _ = _
    rw [← Category.assoc, Scheme.Opens.toSpecΓ_naturality, Category.assoc,
      hl.toSpecΓ_fromSpec, morphismRestrict_ι]
  · unfold a c
    rw [specComp, D.restrict, ← specComp, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun g => g ≫ specMap D.π)
      (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map _ _ (f.preimage_mono le))

set_option maxHeartbeats 1200000 in
theorem twoCharts (f : Y ⟶ X) [IsFinite f] {L R : X.Opens}
    (hl : IsAffineOpen L) (hr : IsAffineOpen R)
    (cover : ∀ x : X, x ∈ L ∨ x ∈ R)
    (s : Γ(X,L)) (t : Γ(X,R))
    (hs : L ⊓ R = X.basicOpen s) (ht : L ⊓ R = X.basicOpen t)
    (inv : X.presheaf.map (homOfLE (inf_le_left : L ⊓ R ≤ L)).op s *
      X.presheaf.map (homOfLE (inf_le_right : L ⊓ R ≤ R)).op t = 1) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ X) (q : Y ⟶ Z), q ≫ p = f ∧ IsClosedImmersion q ∧ Good p := by
  let I := L ⊓ R
  have hi : IsAffineOpen I := by unfold I; rw [hs]; exact hl.basicOpen s
  have il : I ≤ L := inf_le_left
  have ir : I ≤ R := inf_le_right
  let := (f.app L).hom.toAlgebra
  let := (f.app R).hom.toAlgebra
  let := (X.presheaf.map (homOfLE il).op).hom.toAlgebra
  let := (X.presheaf.map (homOfLE ir).op).hom.toAlgebra
  let := (Y.presheaf.map (homOfLE (f.preimage_mono il)).op).hom.toAlgebra
  let := (Y.presheaf.map (homOfLE (f.preimage_mono ir)).op).hom.toAlgebra
  have fl : Module.Finite Γ(X,L) Γ(Y,f ⁻¹ᵁ L) := f.finite_app L hl
  have fr : Module.Finite Γ(X,R) Γ(Y,f ⁻¹ᵁ R) := f.finite_app R hr
  let p : Charts Γ(X,L) Γ(X,R) Γ(Y,f ⁻¹ᵁ L) Γ(Y,f ⁻¹ᵁ R) Γ(X,I) Γ(Y,f ⁻¹ᵁ I) :=
    ⟨s, t, (f.app I).hom, inv,
      fun a => ConcreteCategory.congr_hom (f.naturality (homOfLE il).op).symm a,
      fun b => ConcreteCategory.congr_hom (f.naturality (homOfLE ir).op).symm b,
      hl.isLocalization_of_eq_basicOpen s _ hs, hr.isLocalization_of_eq_basicOpen t _ ht,
      (hl.preimage f).isLocalization_of_eq_basicOpen (f.app L s) _
        ((congrArg (fun O => f ⁻¹ᵁ O) hs).trans (Scheme.preimage_basicOpen f s)),
      (hr.preimage f).isLocalization_of_eq_basicOpen (f.app R t) _
        ((congrArg (fun O => f ⁻¹ᵁ O) ht).trans (Scheme.preimage_basicOpen f t))⟩
  obtain ⟨U, V, e, he⟩ := p.envelope
  obtain ⟨a, l, c, oa, gl, hc, el, ha, hcl, ka⟩ := chartMaps f il hl hi s hs U
  obtain ⟨b, r, d, ob, gr, hd, er, hb, hdr, kb⟩ := chartMaps f ir hr hi t ht V
  let j := specMap e.toAlgHom.toRingHom
  have ji : IsIso j := inferInstanceAs
    (IsIso (Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op).hom)
  refine assemble f hl hr cover a (j ≫ b) l r gl gr ?_ ?_ ?_ c d hc hd hcl hdr
    ((f ⁻¹ᵁ I).toSpecΓ ≫ specMap U.ρ) ((Category.assoc _ _ _).trans ka) ?_
  · rw [el, Category.assoc, er, ← Category.assoc j]
    unfold j
    rw [specComp, show e.toAlgHom.toRingHom.comp (algebraMap Γ(X,I) V.L) =
      algebraMap Γ(X,I) U.L from RingHom.ext e.commutes]
  · intro x hx
    exact ha x ⟨by rw [← hl.range_fromSpec]; exact ⟨l x, rfl⟩, hx⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := hb x ⟨hx, by
      rw [← hr.range_fromSpec]; exact ⟨r x, rfl⟩⟩
    exact ⟨CategoryTheory.inv j y, by simp [← Scheme.Hom.comp_apply]⟩
  · rw [Category.assoc, ← Category.assoc (specMap U.ρ)]
    unfold j
    rw [specComp, he]
    exact kb

/-- ETA-A09, the ambient scheme. The two-chart argument does not require
the Noetherian or locality hypotheses. -/
theorem envelope : Specs.GeoVolumeTwo.EtaEnvelope.envelope.{u} := by
  intro R _ _ _ P Y hf
  let S := Spec (CommRingCat.of R)
  obtain ⟨C⟩ := standardCharts S 1
  have aff (i : Fin 2) : IsAffineOpen (C.opens i) := by
    obtain ⟨e, _⟩ := C.affineCoordinates i
    exact IsAffine.of_isIso ((C.affineIso i ≪≫ e).hom)
  have cov (x : P) : x ∈ C.opens 0 ∨ x ∈ C.opens 1 := by
    have h : x ∈ ⨆ i, C.opens i := by rw [C.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  obtain ⟨Z, p, q, e, hq, hp⟩ := twoCharts Y.hom (aff 0) (aff 1) cov
    (C.coord 0 1) (C.coord 1 0) (standardCharts_overlapOpen C 0 1).symm
    ((inf_comm _ _).trans (standardCharts_overlapOpen C 1 0).symm)
    ((mul_comm _ _).trans (projectiveLine_reciprocal S C))
  exact ⟨Over.mk p, Over.homMk q e, hq, hp⟩

end GeoVolumeTwo.EtaEnvelope
