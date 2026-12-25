import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ConjugationParity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ComplexEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealAffine
import Mathlib.RingTheory.Polynomial.Basic
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_ConjugationParity

open Set MvPolynomial
open Specs.JointGeometry.GEO13_ConjugationParity
open Specs.JointGeometry.GEO13_ComplexEuler
open Specs.JointGeometry.GEO13_EulerIntegral
open Specs.JointGeometry.GEO13_OMin
open JointGeometry.RealAffine
open JointGeometry.GEO13_ComplexEuler (realificationSemialgebraic)
open JointGeometry.GEO13_Pure (definableIffSemialgebraic pureIsOMinimal)
open private dCongr dPull dAnd dFiniteAll from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability

private theorem finite_span {n : ℕ} (A : Set (Poly n)) :
    ∃ d : Finset (Poly n), (↑d : Set (Poly n)) ⊆ A ∧
      Ideal.span A = Ideal.span (↑d : Set (Poly n)) :=
  (Submodule.fg_span_iff_fg_span_finset_subset A).mp
    (IsNoetherian.noetherian (Ideal.span A))

private theorem finite_equations {n : ℕ} {X : Set (Point n)} (hX : isAlgebraic X) :
    ∃ d : Finset (Poly n), ∀ x, x ∈ X ↔ ∀ e ∈ d, eval x e = 0 := by
  obtain ⟨A, rfl⟩ := hX
  obtain ⟨d, hd, he⟩ := finite_span A
  refine ⟨d, fun x => ⟨fun hx e he' => hx e (hd he'), fun hx e he' => ?_⟩⟩
  have hl : Ideal.span (↑d : Set (Poly n)) ≤ RingHom.ker (eval x) :=
    Ideal.span_le.mpr hx
  exact hl (he ▸ Ideal.subset_span he')

/-- The Hilbert basis theorem makes a principal-open cover finite by selecting
finitely many of its defining polynomials that span the same ideal. -/
private theorem finite_quotient_cover {n : ℕ} {X : Set (Point n)} {f : X → ℝ}
    (hf : isRegular f) :
    ∃ (k : ℕ) (g p q : Fin k → Poly n),
      (∀ x : X, ∃ i, x ∈ principalOpen X (g i)) ∧
      ∀ i, representsQuotientOn f (principalOpen X (g i)) (p i) (q i) := by
  classical
  let A : Set (Poly n) := {g | ∃ p q, representsQuotientOn f (principalOpen X g) p q}
  obtain ⟨d, hd, he⟩ := finite_span A
  let e := (Fintype.equivFin ↥(↑d : Set (Poly n))).symm
  let g : Fin _ → Poly n := fun i => (e i).val
  have hg (i : Fin _) : g i ∈ A := hd (e i).property
  choose p q hpq using hg
  refine ⟨_, g, p, q, ?_, hpq⟩
  intro x
  by_contra! hx
  have hl : Ideal.span (↑d : Set (Poly n)) ≤ RingHom.ker (eval x.val) := by
    apply Ideal.span_le.mpr
    intro a ha
    have h := hx (e.symm ⟨a, ha⟩)
    have hz : eval x.val (g (e.symm ⟨a, ha⟩)) = 0 := not_not.mp h
    simpa [g] using hz
  obtain ⟨a, b, c, ha, habc⟩ := hf x
  exact ha (hl (he ▸ Ideal.subset_span (show a ∈ A from ⟨b, c, habc⟩)))

private theorem real_graph {n k : ℕ} {X : Set (Point n)} (f : X → ℝ)
    (d : Finset (Poly n)) (g p q : Fin k → Poly n)
    (hd : ∀ x, x ∈ X ↔ ∀ e ∈ d, eval x e = 0)
    (hcover : ∀ x : X, ∃ i, x ∈ principalOpen X (g i))
    (hq : ∀ i, representsQuotientOn f (principalOpen X (g i)) (p i) (q i))
    (t : ℝ) (x : Point n) :
    Fin.cons t x ∈ clearedGraph (RingHom.id ℝ) d g p q ↔ x ∈ realFiber f t := by
  simp only [clearedGraph, mem_ofPred_eq, Fin.tail_cons, Fin.cons_zero, MvPolynomial.map_id]
  constructor
  · rintro ⟨hx, i, hg, hqi, he⟩
    have hx' := (hd x).mpr hx
    refine ⟨hx', (hq i ⟨x, hx'⟩ hg).2.trans ?_⟩
    exact ((eq_div_iff hqi).mpr he).symm
  · rintro ⟨hx, ht⟩
    obtain ⟨i, hi⟩ := hcover ⟨x, hx⟩
    obtain ⟨hqi, he⟩ := hq i ⟨x, hx⟩ hi
    exact ⟨(hd x).mp hx, i, hi, hqi, (eq_div_iff hqi).mp (ht.symm.trans he)⟩

private theorem constructible_graph {n k : ℕ} (d : Finset (Poly n)) (g p q : Fin k → Poly n) :
    IsComplexConstructible (clearedGraph Complex.ofRealHom d g p q) := by
  let L : Poly n → MvPolynomial (Fin (n + 1)) ℂ :=
    fun a => rename Fin.succ (MvPolynomial.map Complex.ofRealHom a)
  have hL (a : Poly n) (w : Fin (n + 1) → ℂ) :
      eval w (L a) = eval (Fin.tail w) (MvPolynomial.map Complex.ofRealHom a) := by
    rw [show L a = rename Fin.succ (MvPolynomial.map Complex.ofRealHom a) from rfl,
      eval_rename]
    rfl
  let A (a : Poly n) := {w | eval w (L a) = 0}
  let B (i : Fin k) := {w | eval w (MvPolynomial.X 0 * L (q i) - L (p i)) = 0}
  have hA (a : Poly n) : IsComplexConstructible (A a) := .zeroLocus _
  have hB (i : Fin k) : IsComplexConstructible (B i) := .zeroLocus _
  have he : clearedGraph Complex.ofRealHom d g p q =
      (⋂ a ∈ d, A a) ∩ (⋃ i ∈ (Finset.univ : Finset (Fin k)),
        (A (g i))ᶜ ∩ ((A (q i))ᶜ ∩ B i)) := by
    ext w
    simp [clearedGraph, A, B, hL, sub_eq_zero]
  rw [he]
  exact (JointGeometry.GEO13_ComplexEuler.IsComplexConstructible.biInter d
    (fun a _ => hA a)).inter
    (JointGeometry.GEO13_ComplexEuler.IsComplexConstructible.biUnion Finset.univ
      (fun i _ => (hA (g i)).compl.inter ((hA (q i)).compl.inter (hB i))))

private theorem eval_conj {n : ℕ} (a : Poly n) (z : Fin n → ℂ) :
    eval (fun i => star (z i)) (MvPolynomial.map Complex.ofRealHom a) =
      star (eval z (MvPolynomial.map Complex.ofRealHom a)) := by
  rw [eval_map, eval_map]
  have he : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext r
    exact Complex.conj_ofReal r
  simpa only [he, starRingEnd_apply] using (hom_eval₂ a Complex.ofRealHom (starRingEnd ℂ) z).symm

private theorem graph_conj {n k : ℕ} (d : Finset (Poly n)) (g p q : Fin k → Poly n)
    (w : Fin (n + 1) → ℂ) :
    (fun j => star (w j)) ∈ clearedGraph Complex.ofRealHom d g p q ↔
      w ∈ clearedGraph Complex.ofRealHom d g p q := by
  have htail : Fin.tail (fun j => star (w j)) = fun j => star (Fin.tail w j) := rfl
  simp only [clearedGraph, mem_ofPred_eq, htail, eval_conj, ne_eq, star_eq_zero, ← star_mul',
    star_inj]

private theorem graph_ofReal {n k : ℕ} (d : Finset (Poly n)) (g p q : Fin k → Poly n)
    (w : Fin (n + 1) → ℝ) :
    (fun i => (w i : ℂ)) ∈ clearedGraph Complex.ofRealHom d g p q ↔
      w ∈ clearedGraph (RingHom.id ℝ) d g p q := by
  have htail : Fin.tail (fun i => (w i : ℂ)) = Complex.ofRealHom ∘ Fin.tail w := rfl
  simp only [clearedGraph, mem_ofPred_eq, htail, eval_map, ← eval₂_comp, ne_eq,
    eval₂_id, Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero, ← Complex.ofReal_mul,
    Complex.ofReal_inj]

private theorem constructible_fiber {n : ℕ} {Z : Set (Fin (n + 1) → ℂ)}
    (hZ : IsComplexConstructible Z) (t : ℂ) : IsComplexConstructible (complexFiber Z t) := by
  let p : Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
    Fin.cons (MvPolynomial.C t) MvPolynomial.X
  have hp (z : Fin n → ℂ) : (fun i => eval z (p i)) = Fin.cons t z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [p]
  simpa only [hp, complexFiber, Set.preimage] using
    JointGeometry.GEO13_ComplexEuler.IsComplexConstructible.preimage_polynomial hZ p

open JointGeometry.OrderedRing

private noncomputable abbrev RealDef {ι : Type} (P : (ι → ℝ) → Prop) :=
  Definable (pureExpansion ℝ) {x | P x}

private noncomputable local instance : (pureExpansion ℝ).language.Structure ℝ :=
  (pureExpansion ℝ).interpretation

private theorem definable_sign {ι : Type} (a : ι) (s : Sign) :
    RealDef (fun x => s.holds (x a)) := by
  have h : RealDef (fun x : Fin 1 → ℝ => s.holds (x 0)) :=
    (definableIffSemialgebraic _).mpr
      ⟨.atom s (.var 0), rfl, fun _ => Iff.rfl⟩
  exact dPull h (fun _ => a)

private theorem definable_signedEq {ι : Type} (a b : ι) (c : ℝ) :
    RealDef (fun x => x b = c * x a) := by
  have h : RealDef (fun x : Fin 2 → ℝ => x 1 = c * x 0) :=
    (definableIffSemialgebraic _).mpr
      ⟨.atom .zero (.add (.var 1) (.neg (.mul (.const c) (.var 0)))), rfl, fun x => by
        change x 1 = c * x 0 ↔ x 1 + -(c * x 0) = 0
        rw [← sub_eq_add_neg, sub_eq_zero]⟩
  exact dPull h (![a, b])

/-- A coordinate map that scales each selected coordinate has definable graph on
any definable domain. -/
private theorem definable_coordinateMap {m n : ℕ} {S : Set (Fin m → ℝ)}
    (hS : Definable (pureExpansion ℝ) S) (a : Fin n → Fin m) (c : Fin n → ℝ) :
    DefinableMap (pureExpansion ℝ) (fun x : S => fun i => c i * x.val (a i)) := by
  change RealDef (fun z => ∃ x : S,
    z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = fun i => c i * x.val (a i))
  apply dCongr (dAnd (dPull hS Sum.inl) (dFiniteAll fun i =>
    definable_signedEq (Sum.inl (a i)) (Sum.inr i) (c i)))
  intro z
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨hx.symm ▸ x.property, fun i => ?_⟩
    exact (congrFun hy i).trans (congrArg (c i * ·) (congrFun hx (a i)).symm)
  · rintro ⟨hx, hy⟩
    exact ⟨⟨z ∘ Sum.inl, hx⟩, rfl, funext hy⟩

private def imagBlock {n : ℕ} (x : Fin (n + n) → ℝ) (i : Fin n) : ℝ :=
  x (Fin.natAdd n i)

private def realBlock {n : ℕ} (x : Fin (n + n) → ℝ) (i : Fin n) : ℝ :=
  x (Fin.castAdd n i)

private def flip {n : ℕ} (x : Fin (n + n) → ℝ) : Fin (n + n) → ℝ :=
  Fin.append (realBlock x) (fun i => -imagBlock x i)

@[simp] private theorem imag_flip {n : ℕ} (x : Fin (n + n) → ℝ) (i : Fin n) :
    imagBlock (flip x) i = -imagBlock x i := by
  unfold imagBlock flip
  exact Fin.append_right _ _ i

@[simp] private theorem real_flip {n : ℕ} (x : Fin (n + n) → ℝ) (i : Fin n) :
    realBlock (flip x) i = realBlock x i := by
  unfold realBlock flip
  exact Fin.append_left _ _ i

private theorem flip_involutive {n : ℕ} : Function.Involutive (@flip n) := by
  intro x
  change Fin.append (realBlock (flip x)) (fun i => -imagBlock (flip x) i) = x
  simp only [show realBlock (flip x) = realBlock x from funext (real_flip x),
    imag_flip, neg_neg]
  exact Fin.append_castAdd_natAdd (f := x)

private theorem complexPoint_flip {n : ℕ} (x : Fin (n + n) → ℝ) :
    complexPoint (flip x) = fun i => star (complexPoint x i) := by
  funext i
  exact Complex.ext (real_flip x i) (imag_flip x i)

private def firstImag {n : ℕ} (s : Sign) (x : Fin (n + n) → ℝ) : Prop :=
  ∃ i : Fin n, s.holds (imagBlock x i) ∧ ∀ j : Fin n, j < i → imagBlock x j = 0

private theorem definable_firstImag {n : ℕ} (s : Sign) : RealDef (@firstImag n s) := by
  show Definable (pureExpansion ℝ) {x | firstImag s x}
  rw [show {x | firstImag s x} = ⋃ i : Fin n,
    {x | s.holds (imagBlock x i) ∧ ∀ j : Fin n, j < i → imagBlock x j = 0} by
      ext x
      simp [firstImag]]
  apply Set.definable_iUnion_of_finite
  intro i
  exact dAnd (definable_sign _ s) (dCongr
    (dFiniteAll (fun j : Set.Iio i => definable_sign (Fin.natAdd n j.val) .zero))
    (fun x => ⟨fun h j => h j.val j.property, fun h j hj => h ⟨j, hj⟩⟩))

private theorem imag_partition {n : ℕ} (x : Fin (n + n) → ℝ) :
    (∀ i, imagBlock x i = 0) ∨ firstImag .positive x ∨ firstImag .negative x := by
  classical
  by_cases h : ∀ i, imagBlock x i = 0
  · exact Or.inl h
  · push Not at h
    let s := Finset.univ.filter fun i => imagBlock x i ≠ 0
    have hs : s.Nonempty := by obtain ⟨i, hi⟩ := h; exact ⟨i, by simp [s, hi]⟩
    let i := s.min' hs
    have hi : imagBlock x i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hj (j : Fin n) (hji : j < i) : imagBlock x j = 0 := by
      by_contra hn
      exact (not_lt_of_ge (Finset.min'_le s j (by simp [s, hn]))) hji
    rcases lt_or_gt_of_ne hi with hn | hp
    · exact Or.inr (Or.inr ⟨i, hn, hj⟩)
    · exact Or.inr (Or.inl ⟨i, hp, hj⟩)

private theorem opposite_firstImag {n : ℕ} {x : Fin (n + n) → ℝ}
    (hp : firstImag .positive x) (hn : firstImag .negative x) : False := by
  obtain ⟨i, hi, hpi⟩ := hp
  obtain ⟨j, hj, hnj⟩ := hn
  change 0 < imagBlock x i at hi
  change imagBlock x j < 0 at hj
  rcases lt_trichotomy i j with h | rfl | h
  · exact (ne_of_gt hi) (hnj i h)
  · exact (not_lt_of_ge hi.le) hj
  · exact (ne_of_lt hj) (hpi j h)

private theorem firstImag_flip {n : ℕ} (x : Fin (n + n) → ℝ) :
    firstImag .negative (flip x) ↔ firstImag .positive x := by
  simp [firstImag, Sign.holds]

private theorem euler_conjugation {n : ℕ} {S : Set (Fin n → ℂ)}
    (hS : IsComplexConstructible S)
    (hc : ∀ z, (fun i => star (z i)) ∈ S ↔ z ∈ S) :
    Int.ModEq 2 (complexEulerCharacteristic S)
      (eulerCharacteristic (realification {z ∈ S | ∀ i, star (z i) = z i})) := by
  let T := Specs.JointGeometry.GEO13_ComplexEuler.realification S
  let A := T ∩ {x | ∀ i, imagBlock x i = 0}
  let P := T ∩ {x | firstImag .positive x}
  let N := T ∩ {x | firstImag .negative x}
  have hT : Definable (pureExpansion ℝ) T :=
    (definableIffSemialgebraic _).2 (realificationSemialgebraic hS)
  have hA : Definable (pureExpansion ℝ) A :=
    dAnd hT (dFiniteAll (fun i => definable_sign (Fin.natAdd n i) .zero))
  have hP : Definable (pureExpansion ℝ) P := dAnd hT (definable_firstImag .positive)
  have hN : Definable (pureExpansion ℝ) N := dAnd hT (definable_firstImag .negative)
  have hpart : T = A ∪ (P ∪ N) := by
    ext x
    exact ⟨fun hx => by
      rcases imag_partition x with h | h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inr ⟨hx, h⟩),
      fun h => h.elim And.left (fun h => h.elim And.left And.left)⟩
  have hd : Disjoint P N := Set.disjoint_left.mpr fun _ hp hn => opposite_firstImag hp.2 hn.2
  have hd' : Disjoint A (P ∪ N) := by
    apply Set.disjoint_left.mpr
    intro x hx h
    rcases h with h | h
    · obtain ⟨i, hi, _⟩ := h.2
      exact (ne_of_gt (show 0 < imagBlock x i from hi)) (hx.2 i)
    · obtain ⟨i, hi, _⟩ := h.2
      exact (ne_of_lt (show imagBlock x i < 0 from hi)) (hx.2 i)
  have hf : ∀ x, flip x ∈ N ↔ x ∈ P := by
    intro x
    change (complexPoint (flip x) ∈ S ∧ firstImag .negative (flip x)) ↔
      complexPoint x ∈ S ∧ firstImag .positive x
    rw [complexPoint_flip, hc, firstImag_flip]
  let e : P ≃ N :=
    { toFun := fun x => ⟨flip x.val, (hf _).2 x.property⟩
      invFun := fun y => ⟨flip y.val, (hf _).1 (by rw [flip_involutive]; exact y.property)⟩
      left_inv := fun x => Subtype.ext (flip_involutive x.val)
      right_inv := fun y => Subtype.ext (flip_involutive y.val) }
  have he : DefinableMap (pureExpansion ℝ) (fun x => (e x).val) := by
    let c : Fin (n + n) → ℝ := Fin.append (fun _ : Fin n => 1) (fun _ : Fin n => -1)
    convert definable_coordinateMap hP id c using 1
    funext x j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [e, Equiv.coe_fn_mk, flip, c, realBlock, imagBlock, id_eq,
        Fin.append_left, Fin.append_right, one_mul, neg_one_mul]
  have hχ := JointGeometry.GEO13.eulerBijection (pureExpansion ℝ) (pureIsOMinimal ℝ) e he
  have h₁ := JointGeometry.GEO13.eulerAdditive (pureExpansion ℝ) (pureIsOMinimal ℝ)
    P N hP hN hd
  have h₂ := JointGeometry.GEO13.eulerAdditive (pureExpansion ℝ) (pureIsOMinimal ℝ)
    A (P ∪ N) hA (Set.Definable.union hP hN) hd'
  rw [h₁, ← hpart, ← hχ] at h₂
  have hfixed : Specs.JointGeometry.GEO13_ComplexEuler.realification
      {z ∈ S | ∀ i, star (z i) = z i} = A := by
    ext x
    change (complexPoint x ∈ S ∧ ∀ i, star (complexPoint x i) = complexPoint x i) ↔
      complexPoint x ∈ S ∧ ∀ i, imagBlock x i = 0
    simp only [Complex.star_def, Complex.conj_eq_iff_im]
    rfl
  change Int.ModEq 2 (eulerCharacteristic T) _
  rw [hfixed, h₂, Int.modEq_iff_dvd]
  exact ⟨-eulerCharacteristic P, by omega⟩

set_option maxHeartbeats 600000 in
private theorem fixed_fiber {n k : ℕ} {X : Set (Point n)} {f : X → ℝ}
    (d : Finset (Poly n)) (g p q : Fin k → Poly n)
    (hgraph : ∀ t x, Fin.cons t x ∈ clearedGraph (RingHom.id ℝ) d g p q ↔ x ∈ realFiber f t)
    (t : ℝ) :
    {z ∈ complexFiber (clearedGraph Complex.ofRealHom d g p q) (t : ℂ) |
        ∀ i, star (z i) = z i} =
      (fun x : Point n => fun i => (x i : ℂ)) '' realFiber f t := by
  have hm (x : Point n) : (fun i => (x i : ℂ)) ∈
      complexFiber (clearedGraph Complex.ofRealHom d g p q) (t : ℂ) ↔ x ∈ realFiber f t := by
    have h : Fin.cons (t : ℂ) (fun i => (x i : ℂ)) =
        fun i => ((Fin.cons (α := fun _ => ℝ) t x i : ℝ) : ℂ) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    simp only [complexFiber, Set.mem_ofPred_eq]
    exact (Iff.of_eq (congrArg (· ∈ clearedGraph Complex.ofRealHom d g p q) h)).trans
      ((graph_ofReal d g p q (Fin.cons t x)).trans (hgraph t x))
  ext z
  constructor
  · rintro ⟨hz, hc⟩
    have h : (fun i => ((z i).re : ℂ)) = z :=
      funext fun i => Complex.conj_eq_iff_re.mp (hc i)
    exact ⟨fun i => (z i).re, (hm _).mp (h.symm ▸ hz), h⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(hm x).mpr hx, fun i => Complex.conj_ofReal (x i)⟩

private theorem euler_fixed_image {n : ℕ} {S : Set (Fin n → ℂ)} {U : Set (Point n)}
    (hS : IsComplexConstructible S)
    (hU : {z ∈ S | ∀ i, star (z i) = z i} =
      (fun x : Point n => fun i => (x i : ℂ)) '' U) :
    eulerCharacteristic (Specs.JointGeometry.GEO13_ComplexEuler.realification
      {z ∈ S | ∀ i, star (z i) = z i}) = eulerCharacteristic U := by
  let A := Specs.JointGeometry.GEO13_ComplexEuler.realification
    {z ∈ S | ∀ i, star (z i) = z i}
  have hA : Definable (pureExpansion ℝ) A :=
    dAnd ((definableIffSemialgebraic _).2 (realificationSemialgebraic hS))
      (dCongr (dFiniteAll (fun i => definable_sign (Fin.natAdd n i) .zero))
        (fun x => by
          change (∀ i, star (complexPoint x i) = complexPoint x i) ↔
            ∀ i, imagBlock x i = 0
          simp only [Complex.star_def, Complex.conj_eq_iff_im]
          rfl))
  have hmem (x : Fin (n + n) → ℝ) : x ∈ A ↔
      realBlock x ∈ U ∧ ∀ i, imagBlock x i = 0 := by
    change complexPoint x ∈ {z ∈ S | ∀ i, star (z i) = z i} ↔ _
    rw [hU]
    constructor
    · rintro ⟨y, hy, he⟩
      have hr : y = realBlock x := funext fun i => congrArg Complex.re (congrFun he i)
      exact ⟨hr ▸ hy, fun i => (congrArg Complex.im (congrFun he i)).symm⟩
    · rintro ⟨hx, hi⟩
      exact ⟨realBlock x, hx, funext fun i => Complex.ext rfl (hi i).symm⟩
  let pad (y : Point n) := Fin.append y (fun _ : Fin n => (0 : ℝ))
  have hr (y : Point n) : realBlock (pad y) = y :=
    funext fun i => Fin.append_left ..
  have hi (y : Point n) (i : Fin n) : imagBlock (pad y) i = 0 :=
    Fin.append_right ..
  let e : A ≃ U :=
    { toFun := fun x => ⟨realBlock x.val, ((hmem _).mp x.property).1⟩
      invFun := fun y => ⟨pad y.val, (hmem _).mpr ⟨by rw [hr]; exact y.property, hi y.val⟩⟩
      left_inv := fun x => Subtype.ext (by
        change pad (realBlock x.val) = x.val
        conv_lhs => unfold pad
        rw [show (fun _ : Fin n => (0 : ℝ)) = imagBlock x.val from
          funext fun i => (((hmem _).mp x.property).2 i).symm]
        exact Fin.append_castAdd_natAdd)
      right_inv := fun y => Subtype.ext (hr y.val) }
  have he : DefinableMap (pureExpansion ℝ) (fun x => (e x).val) := by
    change DefinableMap (pureExpansion ℝ) (fun x : A => fun i => x.val (Fin.castAdd n i))
    simpa only [one_mul] using definable_coordinateMap hA (Fin.castAdd n) (fun _ => 1)
  exact JointGeometry.GEO13.eulerBijection (pureExpansion ℝ) (pureIsOMinimal ℝ) e he

theorem conjugationParity : conjugationParityStatement := by
  intro n X f hX hf
  obtain ⟨d, hd⟩ := finite_equations hX
  obtain ⟨k, g, p, q, hcover, hquot⟩ := finite_quotient_cover hf
  have hg := real_graph f d g p q hd hcover hquot
  have hZ := constructible_graph d g p q
  have hc := graph_conj d g p q
  refine ⟨d, k, g, p, q, hg, hZ, hc, fun t => ⟨fixed_fiber d g p q hg t, ?_⟩⟩
  let Z := clearedGraph Complex.ofRealHom d g p q
  have hS := constructible_fiber hZ (t : ℂ)
  have hsc (z : Fin n → ℂ) :
      (fun i => star (z i)) ∈ complexFiber Z (t : ℂ) ↔ z ∈ complexFiber Z (t : ℂ) := by
    have he : Fin.cons (t : ℂ) (fun i => star (z i)) =
        fun i => star (Fin.cons (α := fun _ => ℂ) (t : ℂ) z i) := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      simpa only [Fin.cons_zero, starRingEnd_apply] using (Complex.conj_ofReal t).symm
    exact (Iff.of_eq (congrArg (· ∈ Z) he)).trans (hc (Fin.cons (t : ℂ) z))
  have he := euler_conjugation hS hsc
  rw [euler_fixed_image hS (fixed_fiber d g p q hg t)] at he
  exact he

end JointGeometry.GEO13_ConjugationParity
