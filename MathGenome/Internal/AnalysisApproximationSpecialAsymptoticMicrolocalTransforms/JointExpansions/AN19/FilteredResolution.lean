import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FilteredResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.RegularKoszul
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D05_01

noncomputable section
universe u
namespace JointExpansions.AN19.Filtered
open CategoryTheory TopologicalSpace FourVolumes.AN05 OperatorSpec
set_option maxHeartbeats 1200000
variable {D : Type u} [Ring D] {B : Order D}

lemma monoF {i j : ℤ} {a : D} (h : a ∈ B.F i) (l : i ≤ j) : a ∈ B.F j := B.mono l h

lemma rep {k : ℤ} {a : D} (h : a ∈ B.F k) :
    ∃ p : rees B, p.val = Polynomial.monomial k.toNat a ∧
      top B k a = Ideal.Quotient.mk _ p := by
  unfold top
  split
  · exact ⟨_,rfl,rfl⟩
  · next hn =>
    have e := B.low k (by by_contra! hh; exact hn ⟨hh,h⟩) a h
    subst a
    exact ⟨0, by simp, (map_zero _).symm⟩

lemma top_zero_iff {k : ℤ} {a : D} (h : a ∈ B.F k) :
    top B k a = 0 ↔ a ∈ B.F (k-1) := by
  by_cases hk : k < 0
  · rw [B.low k hk a h]
    simp [top,hk.not_ge]
  obtain ⟨p,hp,e⟩ := rep h
  rw [e,Ideal.Quotient.eq_zero_iff_mem]
  change (∀ n : ℕ, p.val.coeff n ∈ B.F (n-1)) ↔ _
  rw [hp]
  constructor
  · intro H
    simpa [Polynomial.coeff_monomial, Int.toNat_of_nonneg (le_of_not_gt hk)] using H k.toNat
  · intro H n
    rw [Polynomial.coeff_monomial]
    split
    · rw [show (n:ℤ) = k by omega]; exact H
    · simp

@[simp] lemma top_zero (B : Order D) (k : ℤ) : top B k 0 = 0 :=
  (top_zero_iff (B.F k).zero_mem).mpr (B.F _).zero_mem

lemma top_sub {k : ℤ} {a b : D} (ha : a ∈ B.F k) (hb : b ∈ B.F k) :
    top B k (a-b) = top B k a - top B k b := by
  obtain ⟨p,hp,e⟩ := rep ha
  obtain ⟨q,hq,f⟩ := rep hb
  obtain ⟨r,hr,g⟩ := rep ((B.F _).sub_mem ha hb)
  rw [g,e,f,← map_sub]
  congr 1
  apply Subtype.ext
  change r.val = p.val - q.val
  rw [hr,hp,hq,map_sub]

lemma top_mul {k : ℤ} {a b : D} {d : ℕ} (ha : a ∈ B.F (k-d)) (hb : b ∈ B.F d) :
    top B k (a*b) = top B d b * top B (k-d) a := by
  by_cases h : k-(d:ℤ) < 0
  · rw [B.low _ h a ha]; simp
  have t := B.mul ha hb
  rw [sub_add_cancel] at t
  obtain ⟨p,hp,e⟩ := rep ha
  obtain ⟨q,hq,f⟩ := rep hb
  obtain ⟨r,hr,g⟩ := rep t
  rw [g,e,f,mul_comm,← map_mul]
  congr 1
  apply Subtype.ext
  change r.val = p.val * q.val
  rw [hr,hp,hq,Polynomial.monomial_mul_monomial,show (k-d).toNat + (d:ℤ).toNat = k.toNat by omega]

lemma proj_mk (k : ℤ) (p : rees B) :
    proj B k (Ideal.Quotient.mk _ p) = top B k (p.val.coeff k.toNat) := by
  by_cases h : k < 0
  · simp [proj,top,h.not_ge]
  let q := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (lower B) p)).choose
  have e : q-p ∈ lower B := Ideal.Quotient.eq.mp
    (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (lower B) p)).choose_spec
  have t : (k.toNat:ℤ) = k := by omega
  have a := q.property k.toNat
  have b := p.property k.toNat
  have c : (q.val-p.val).coeff k.toNat ∈ B.F ((k.toNat:ℤ)-1) := e _
  rw [Polynomial.coeff_sub,t] at c
  rw [t] at a b
  apply sub_eq_zero.mp
  rw [show proj B k (Ideal.Quotient.mk _ p) = top B k (q.val.coeff k.toNat) from rfl,
    ← top_sub a b]
  exact (top_zero_iff ((B.F _).sub_mem a b)).mpr c

lemma proj_top {k : ℤ} {a : D} (h : a ∈ B.F k) :
    proj B k (top B k a) = top B k a := by
  obtain ⟨p,hp,e⟩ := rep h
  rw [e,proj_mk,hp,Polynomial.coeff_monomial,ite_eq_left rfl,e]

lemma proj_sub (k : ℤ) (a b : Gr B) :
    proj B k (a-b) = proj B k a - proj B k b := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_sub,proj_mk,proj_mk,proj_mk]
  by_cases h : k < 0
  · simp [top,h.not_ge]
  change top B k ((p.val-q.val).coeff _) = _
  rw [Polynomial.coeff_sub]
  apply top_sub
  · simpa [Int.toNat_of_nonneg (le_of_not_gt h)] using p.property k.toNat
  · simpa [Int.toNat_of_nonneg (le_of_not_gt h)] using q.property k.toNat

lemma proj_mul {b : D} {d : ℕ} (hb : b ∈ B.F d) (k : ℤ) (y : Gr B) :
    proj B k (top B d b * y) = top B d b * proj B (k-d) y := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨q,hq,e⟩ := rep hb
  rw [mul_comm,e,← map_mul,proj_mk,proj_mk,← e]
  change top B k ((p.val*q.val).coeff _) = _
  rw [hq]
  by_cases h : k-(d:ℤ) < 0
  · have z : proj B (k-d) (Ideal.Quotient.mk _ p) = 0 := by simp [proj,top,show ¬ (d:ℤ) ≤ k by omega]
    rw [proj_mk] at z
    rw [z,mul_zero]
    by_cases hk : k < 0
    · simp [top,hk.not_ge]
    rw [Polynomial.coeff_mul,Finset.sum_eq_zero,top_zero]
    rintro ⟨i,j⟩ hij
    have t : i+j = k.toNat := Finset.mem_antidiagonal.mp hij
    simp [Polynomial.coeff_monomial,show d ≠ j by omega]
  · have a := p.property (k-d).toNat
    rw [Int.toNat_of_nonneg (le_of_not_gt h)] at a
    rw [show k.toNat = (k-d).toNat + (d:ℤ).toNat by omega,
      Polynomial.coeff_mul_monomial, top_mul a hb]

structure Good (A : Term B) : Prop where
  free : Module.Free D A.M
  mono : Monotone A.F
  low : ∀ k, k < 0 → ∀ x ∈ A.F k, x = 0
  exh : ∀ x, ∃ k, x ∈ A.F k
  sub : ∀ k, ∀ x ∈ A.F k, ∀ y ∈ A.F k, A.sym k (x-y) = A.sym k x - A.sym k y
  ker : ∀ k, ∀ x ∈ A.F k, A.sym k x = 0 ↔ x ∈ A.F (k-1)
  fix : ∀ k, ∀ x ∈ A.F k, A.part k (A.sym k x) = A.sym k x
  lift : ∀ k y, ∃ x ∈ A.F k, A.sym k x = A.part k y
  psub : ∀ k x y, A.part k (x-y) = A.part k x - A.part k y
  right : ∀ (d : ℕ) (b : D), b ∈ B.F d → ∀ k, ∀ x ∈ A.F (k-d),
    A.right b x ∈ A.F k ∧ A.sym k (A.right b x) = top B d b • A.sym (k-d) x
  pright : ∀ (d : ℕ) (b : D), b ∈ B.F d → ∀ k y,
    A.part k (top B d b • y) = top B d b • A.part (k-d) y
  comm : ∀ a b : D, Commute a b → ∀ x, A.right a (A.right b x) = A.right b (A.right a x)

lemma goodBase (B : Order D) : Good (base B) where
  free := inferInstanceAs (Module.Free D D)
  mono := B.mono
  low := B.low
  exh := B.exh
  sub _ _ h _ g := top_sub h g
  ker _ _ h := top_zero_iff h
  fix _ _ h := proj_top h
  lift k y := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    change ∃ x ∈ B.F k, top B k x = proj B k _
    rw [proj_mk]
    by_cases h : k < 0
    · exact ⟨0,by simp, by simp [top,h.not_ge]⟩
    exact ⟨_, by simpa [Int.toNat_of_nonneg (le_of_not_gt h)] using p.property k.toNat,rfl⟩
  psub := proj_sub
  right d b hb k x hx := ⟨by have t := B.mul hx hb; rw [sub_add_cancel] at t; exact t,top_mul hx hb⟩
  pright _ _ h := proj_mul h
  comm a b h x := by
    change D at x
    change (x : D)*b*a = (x : D)*a*b
    rw [mul_assoc,mul_assoc,h.eq]

lemma goodVoid (B : Order D) : Good (voidTerm B) := by
  have : Subsingleton (voidTerm B).M := inferInstanceAs (Subsingleton (Fin 0 → D))
  have : Subsingleton (voidTerm B).N := inferInstanceAs (Subsingleton (Fin 0 → Gr B))
  have m (k) (x : (voidTerm B).M) : x ∈ (voidTerm B).F k := by
    rw [Subsingleton.elim x 0]; exact AddSubgroup.zero_mem _
  exact ⟨inferInstanceAs (Module.Free D (Fin 0 → D)),fun _ _ _ _ _ => m _ _,
    fun _ _ _ _ => Subsingleton.elim .., fun x => ⟨0,m _ _⟩,
    fun _ _ _ _ _ => Subsingleton.elim .., fun _ _ _ => iff_of_true (Subsingleton.elim ..) (m _ _),
    fun _ _ _ => Subsingleton.elim ..,fun _ _ => ⟨0,m _ _,Subsingleton.elim ..⟩,
    fun _ _ _ => Subsingleton.elim ..,fun _ _ _ _ _ _ => ⟨m _ _,Subsingleton.elim ..⟩,
    fun _ _ _ _ _ => Subsingleton.elim ..,fun _ _ _ _ => Subsingleton.elim ..⟩

variable {A C E : Term B}
lemma goodJoin (a : Good A) (c : Good C) (d : ℕ) : Good (join A C d) where
  free := by
    have := a.free
    have := c.free
    exact inferInstanceAs (Module.Free D (A.M × C.M))
  mono := fun i j h x hx => ⟨a.mono h hx.1,c.mono (by omega) hx.2⟩
  low := fun k h x hx => Prod.ext (a.low k h _ hx.1) (c.low (k-d) (by omega) _ hx.2)
  exh x := by
    obtain ⟨i,hi⟩ := a.exh x.1
    obtain ⟨j,hj⟩ := c.exh x.2
    exact ⟨max i (j+d),a.mono (le_max_left ..) hi,c.mono (by omega) hj⟩
  sub k x hx y hy := Prod.ext (a.sub k _ hx.1 _ hy.1) (c.sub _ _ hx.2 _ hy.2)
  ker k x hx := by
    change (A.sym k x.1,C.sym (k-d) x.2) = ((0:A.N),(0:C.N)) ↔
      x.1 ∈ A.F (k-1) ∧ x.2 ∈ C.F (k-1-d)
    rw [Prod.mk.injEq,a.ker _ _ hx.1,c.ker _ _ hx.2,show k-1-d = k-d-1 by omega]
  fix k x hx := Prod.ext (a.fix _ _ hx.1) (c.fix _ _ hx.2)
  lift k y := by
    obtain ⟨x,h,e⟩ := a.lift k y.1
    obtain ⟨z,g,f⟩ := c.lift (k-d) y.2
    exact ⟨(x,z),⟨h,g⟩,Prod.ext e f⟩
  psub k x y := Prod.ext (a.psub k x.1 y.1) (c.psub (k-d) x.2 y.2)
  right i b h k x hx := by
    have t := a.right i b h k _ hx.1
    have u := c.right i b h (k-d) x.2
    rw [show k-d-i = k-i-d by omega] at u
    exact ⟨⟨t.1,(u hx.2).1⟩, Prod.ext t.2 (u hx.2).2⟩
  pright i b h k y := by
    have t := c.pright i b h (k-d) y.2
    rw [show k-d-i = k-i-d by omega] at t
    exact Prod.ext (a.pright i b h k y.1) t
  comm u v h x := Prod.ext (a.comm u v h x.1) (c.comm u v h x.2)

lemma Good.zero (a : Good A) (k : ℤ) : A.sym k 0 = 0 :=
  (a.ker _ _ (A.F _).zero_mem).mpr (A.F _).zero_mem

lemma Good.pzero (a : Good A) (k : ℤ) : A.part k 0 = 0 := by
  simpa using a.psub k 0 0

lemma Good.add (a : Good A) {k : ℤ} {x y : A.M} (hx : x ∈ A.F k) (hy : y ∈ A.F k) :
    A.sym k (x+y) = A.sym k x + A.sym k y := by
  have t := a.sub k _ ((A.F _).add_mem hx hy) _ hy
  rw [add_sub_cancel_right] at t
  exact (sub_eq_iff_eq_add.mp t.symm)

lemma Good.padd (a : Good A) (k : ℤ) (x y : A.N) :
    A.part k (x+y) = A.part k x + A.part k y := by
  have t := a.psub k (x+y) y
  rw [add_sub_cancel_right] at t
  exact sub_eq_iff_eq_add.mp t.symm

def Central (s : Ops D) (b : D) := ∀ p ∈ s, Commute p.2 b

structure OK (f : Arrow A C) (s : Ops D) : Prop where
  comp : compatible f
  part : ∀ k y, C.part k (f.g y) = f.g (A.part k y)
  right : ∀ b, Central s b → ∀ x, f.f (A.right b x) = C.right b (f.f x)

variable {s : Ops D} {p : ℕ × D}

def row (f : Arrow A C) (p : ℕ × D) : Arrow (join A C p.1) C :=
  ⟨f.f.coprod (C.right p.2),f.g.coprod (top B p.1 p.2 • LinearMap.id)⟩

def block (f : Arrow A C) (g : Arrow C E) (p : ℕ × D) :
    Arrow (join A C p.1) (join C E p.1) :=
  ⟨(row f p).f.prod (LinearMap.coprod 0 (-g.f)),
    (row f p).g.prod (LinearMap.coprod 0 (-g.g))⟩

lemma rowOK {f : Arrow A C} (c : Good C) (hf : OK f s) (hp : p.2 ∈ B.F p.1) :
    OK (row f p) (s ++ [p]) := by
  constructor
  · intro k x hx
    obtain ⟨t,u⟩ := hf.comp k x.1 hx.1
    obtain ⟨v,w⟩ := c.right _ _ hp k x.2 hx.2
    refine ⟨(C.F _).add_mem t v,?_⟩
    exact (c.add t v).trans (congrArg₂ (· + ·) u w)
  · intro k y
    exact (c.padd k (f.g y.1) (top B p.1 p.2 • y.2)).trans
      (congrArg₂ (· + ·) (hf.part k y.1) (c.pright _ _ hp k y.2))
  · intro b hb x
    change f.f (A.right b x.1) + C.right p.2 (C.right b x.2) =
      C.right b (f.f x.1 + C.right p.2 x.2)
    rw [hf.right b (fun q h => hb q (by simp [h])),map_add,c.comm _ _ (hb p (by simp))]

lemma blockOK {f : Arrow A C} {g : Arrow C E} (c : Good C) (e : Good E)
    (hf : OK f s) (hg : OK g s) (hp : p.2 ∈ B.F p.1) :
    OK (block f g p) (s ++ [p]) := by
  have h := rowOK c hf hp
  constructor
  · intro k x hx
    obtain ⟨t,u⟩ := h.comp k x hx
    obtain ⟨v,w⟩ := hg.comp (k-p.1) x.2 hx.2
    refine ⟨⟨t,?_⟩,Prod.ext u ?_⟩
    · change (0:E.M) + -g.f x.2 ∈ E.F _
      rw [zero_add]; exact (E.F _).neg_mem v
    · change E.sym (k-p.1) (0 + -g.f x.2) = 0 + -g.g (C.sym (k-p.1) x.2)
      rw [← sub_eq_add_neg, e.sub _ _ (E.F _).zero_mem _ v,e.zero,w,sub_eq_add_neg]
  · intro k y
    refine Prod.ext (h.part k y) ?_
    change E.part (k-p.1) (0 + -g.g y.2) = 0 + -g.g (C.part (k-p.1) y.2)
    rw [← sub_eq_add_neg,e.psub,e.pzero,hg.part,sub_eq_add_neg]
  · intro b hb x
    refine Prod.ext (h.right b hb x) ?_
    change (0:E.M) + -g.f (C.right b x.2) = E.right b (0 + -g.f x.2)
    rw [hg.right b (fun q hq => hb q (by simp [hq])),map_add,map_zero,map_neg]

def ZeroPair (f : Arrow A C) (g : Arrow C E) := ∀ x, g.f (f.f x) = 0

lemma rowSquare {f : Arrow A C} {g : Arrow C E} (hg : OK g s) (hs : ZeroPair f g)
    (hc : Central s p.2) : ZeroPair (block f g p) (row g p) := by
  intro x
  change g.f (f.f x.1 + C.right p.2 x.2) + E.right p.2 (0 + -g.f x.2) = 0
  simp [hs x.1,hg.right _ hc]

variable {T : Term B}
lemma blockSquare {f : Arrow A C} {g : Arrow C E} {l : Arrow E T}
    (hg : OK g s) (hs : ZeroPair f g) (ht : ZeroPair g l)
    (hc : Central s p.2) : ZeroPair (block f g p) (block g l p) := by
  intro x
  refine Prod.ext (rowSquare (p := p) hg hs hc x) ?_
  change (0:T.M) + -l.f (0 + -g.f x.2) = 0
  simp [ht x.2]

lemma rangeStep (C : Chain B) (h : LinearMap.range C.first.f = leftIdeal s)
    (p : ℕ × D) : LinearMap.range (extend C p).first.f = leftIdeal (s ++ [p]) := by
  change LinearMap.range (C.first.f.coprod (LinearMap.mulRight D p.2)) = _
  erw [LinearMap.range_coprod,h]
  have incl (q : ℕ × D) (hq : q ∈ s ++ [p]) : q.2 ∈ leftIdeal (s ++ [p]) :=
    Submodule.subset_span ⟨⟨q,hq⟩,rfl⟩
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨q,hq⟩,rfl⟩
      exact incl q (by simp [hq])
    · rintro _ ⟨a,rfl⟩
      exact Submodule.smul_mem _ a (incl p (by simp))
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨q,hq⟩,rfl⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨q,hq⟩,rfl⟩)
    · have e := List.mem_singleton.mp hq
      subst q
      exact Submodule.mem_sup_right ⟨1,one_mul p.2⟩

structure Valid (C : Chain B) (s : Ops D) : Prop where
  good : ∀ n, Good (C.pos n)
  first : OK C.first s
  higher : ∀ n, OK (C.higher n) s
  range : LinearMap.range C.first.f = leftIdeal s
  sq : ZeroPair (C.higher 0) C.first
  sq' : ∀ n, ZeroPair (C.higher (n+1)) (C.higher n)

lemma validStep {C : Chain B} (v : Valid C s) (hp : p.2 ∈ B.F p.1)
    (hc : Central s p.2) : Valid (extend C p) (s ++ [p]) where
  good
    | 0 => goodJoin (v.good 0) (goodBase B) p.1
    | n+1 => goodJoin (v.good (n+1)) (v.good n) p.1
  first := rowOK (goodBase B) v.first hp
  higher
    | 0 => blockOK (v.good 0) (goodBase B) (v.higher 0) v.first hp
    | n+1 => blockOK (v.good (n+1)) (v.good n) (v.higher (n+1)) (v.higher n) hp
  range := rangeStep C v.range p
  sq := rowSquare (p := p) v.first v.sq hc
  sq'
    | 0 => blockSquare (p := p) (v.higher 0) (v.sq' 0) v.sq hc
    | n+1 => blockSquare (p := p) (v.higher (n+1)) (v.sq' (n+1)) (v.sq' n) hc

lemma gradedStep (C : Chain B) (p : ℕ × D) :
    graded (extend C p) = Koszul.cone (graded C) (top B p.1 p.2) := by
  unfold graded Koszul.cone
  congr 1
  · funext n; cases n <;> rfl
  all_goals
    apply Function.hfunext rfl
    intro n m h
    obtain rfl := eq_of_heq h
    cases n <;> rfl

lemma zeroOK (c : Good C) : OK (⟨0,0⟩ : Arrow A C) [] where
  comp k _ _ := ⟨(C.F _).zero_mem,c.zero k⟩
  part k _ := c.pzero k
  right b _ _ := (map_zero (C.right b)).symm

lemma validChain (B : Order D) (s : Ops D) (hp : ∀ p ∈ s, p.2 ∈ B.F p.1)
    (hc : ∀ p ∈ s, ∀ q ∈ s, Commute p.2 q.2) :
    Valid (chain B s) s ∧ graded (chain B s) = Koszul.complex (syms B s) := by
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨⟨fun _ => goodVoid B,zeroOK (goodBase B),fun _ => zeroOK (goodVoid B),
      ?_,fun _ => rfl,fun _ _ => rfl⟩,rfl⟩
    change LinearMap.range (0 : (Fin 0 → D) →ₗ[D] D) = _
    have e : Set.range (fun p : {p : ℕ × D // p ∈ ([] : Ops D)} => p.val.2) = ∅ := by
      ext x
      simp
    rw [leftIdeal,e,Submodule.span_empty,LinearMap.range_zero]
  | append_singleton s p ih =>
    have t : ∀ q ∈ s, q ∈ s ++ [p] := fun q h => by simp [h]
    obtain ⟨v,g⟩ := ih (fun q h => hp q (t q h)) (fun q h r j => hc q (t q h) r (t r j))
    rw [show chain B (s ++ [p]) = extend (chain B s) p by simp [chain]]
    refine ⟨validStep v (hp p (by simp)) (fun q h => hc q (t q h) p (by simp)),?_⟩
    rw [gradedStep,g,show syms B (s ++ [p]) = syms B s ++ [top B p.1 p.2] by simp [syms],
      Koszul.complex_append]

/-- Lift just the prescribed homogeneous part of a graded boundary. -/
lemma reduce {f : Arrow A C} (a : Good A) (c : Good C) (hf : OK f s)
    {k : ℤ} {x : C.M} (hx : x ∈ C.F k) (h : ∃ y, f.g y = C.sym k x) :
    ∃ z ∈ A.F k, x - f.f z ∈ C.F (k-1) := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz,e⟩ := a.lift k y
  obtain ⟨m,n⟩ := hf.comp k z hz
  refine ⟨z,hz,(c.ker _ _ ((C.F _).sub_mem hx m)).mp ?_⟩
  rw [c.sub _ _ hx _ m,n,e,← hf.part,hy,c.fix _ _ hx,sub_self]

lemma descend {f : Arrow A C} {g : Arrow C E} (a : Good A) (c : Good C) (e : Good E)
    (hf : OK f s) (hg : OK g s) 
    (he : ∀ x, g.g x = 0 → ∃ y, f.g y = x)
    (k : ℤ) (x : C.M) (hx : x ∈ C.F k) (h : g.f x ∈ E.F (k-1)) :
    ∃ z ∈ A.F k, x - f.f z ∈ C.F (k-1) := by
  apply reduce a c hf hx
  apply he
  obtain ⟨u,v⟩ := hg.comp k x hx
  rw [← v]
  exact (e.ker _ _ u).mpr h

lemma exactLift {f : Arrow A C} {g : Arrow C E} (a : Good A) (c : Good C) (e : Good E)
    (hf : OK f s) (hg : OK g s) (hs : ZeroPair f g)
    (he : ∀ x, g.g x = 0 → ∃ y, f.g y = x)
    (x : C.M) (hx : g.f x = 0) : ∃ y, f.f y = x := by
  obtain ⟨k,hk⟩ := c.exh x
  suffices ∀ n : ℕ, ∀ x ∈ C.F (n-1), g.f x = 0 → ∃ y, f.f y = x from
    this (k+1).toNat x (c.mono (by omega) hk) hx
  intro n
  induction n with
  | zero =>
    intro z hz _
    exact ⟨0,(map_zero _).trans (c.low _ (by omega) z hz).symm⟩
  | succ n ih =>
    intro z hz h
    rw [show ((n+1:ℕ):ℤ)-1 = n by omega] at hz
    obtain ⟨w,_,hw⟩ := descend a c e hf hg he n z hz (by rw [h]; simp)
    obtain ⟨v,hv⟩ := ih _ hw (by rw [map_sub,h,hs w,sub_self])
    exact ⟨v+w,by rw [map_add,hv,sub_add_cancel]⟩

lemma strictLift {f : Arrow A C} {g : Arrow C E} (a : Good A) (c : Good C) (e : Good E)
    (hf : OK f s) (hg : OK g s) (hs : ZeroPair f g)
    (he : ∀ x, g.g x = 0 → ∃ y, f.g y = x)
    (k : ℤ) (y : E.M) (hy : y ∈ E.F k) (h : y ∈ LinearMap.range g.f) :
    ∃ x ∈ C.F k, g.f x = y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨j,hj⟩ := c.exh z
  suffices ∀ n : ℕ, ∀ z ∈ C.F (k+n), g.f z = y → ∃ x ∈ C.F k, g.f x = y from
    this (j-k).toNat z (c.mono (by omega) hj) hz
  intro n
  induction n with
  | zero => simpa using fun z (h : z ∈ C.F k) (hz : g.f z = y) => Exists.intro z (And.intro h hz)
  | succ n ih =>
    intro w hw h
    have t : k + ((n+1:ℕ):ℤ) - 1 = k+n := by omega
    obtain ⟨v,_,hv⟩ := descend a c e hf hg he _ w hw (by rw [h,t]; exact e.mono (by omega) hy)
    rw [t] at hv
    exact ih _ hv (by rw [map_sub,h,hs v,sub_zero])

theorem resolve (B : Order D) : statement B := by
  intro s hp hc hr
  obtain ⟨v,g⟩ := validChain B s hp hc
  have he := Koszul.exactPositive _ _ hr
  have hi := Koszul.range_first _ (syms B s)
  rw [← g] at he hi
  let C := chain B s
  change LinearMap.range C.first.g = _ at hi
  have strict : ∀ k, ∀ a ∈ B.F k, a ∈ leftIdeal s →
      ∃ x ∈ (C.pos 0).F k, C.first.f x = a := by
    intro k a ha h
    rw [← v.range] at h
    exact strictLift (v.good 1) (v.good 0) (goodBase B) (v.higher 0) v.first v.sq he.1 k a ha h
  refine ⟨g,fun n => (v.good n).free,v.first.comp,fun n => (v.higher n).comp,
    v.range,v.sq,v.sq',exactLift (v.good 1) (v.good 0) (goodBase B) (v.higher 0)
      v.first v.sq he.1,fun n => exactLift (v.good (n+2)) (v.good (n+1)) (v.good n)
      (v.higher (n+1)) (v.higher n) (v.sq' n) (he.2 n),strict,?_⟩
  intro k a ha
  rw [← hi]
  constructor
  · intro h
    obtain ⟨z,_,hz⟩ := reduce (v.good 0) (goodBase B) v.first ha h
    exact ⟨C.first.f z, v.range ▸ (show C.first.f z ∈ LinearMap.range C.first.f from ⟨z,rfl⟩), hz⟩
  · rintro ⟨b,hb,hab⟩
    have t : b ∈ B.F k := by
      simpa using (B.F k).sub_mem ha (monoF hab (by omega))
    obtain ⟨x,hx,rfl⟩ := strict k b t hb
    have e := (top_zero_iff ((B.F k).sub_mem ha t)).mpr hab
    rw [top_sub ha t] at e
    exact ⟨_, (v.first.comp k x hx).2.symm.trans (sub_eq_zero.mp e).symm⟩

section
variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A) (x : X)
open TopCat.Presheaf
def atPoint {U : Opens X} (h : x ∈ U) : operators O U →+* St O x :=
  ((operatorPresheaf O).germ U x h).hom

lemma common {i j : ℤ} {a b : St O x} (ha : localOrder O x i a) (hb : localOrder O x j b) :
    ∃ (U : Opens X) (h : x ∈ U) (P Q : operators O U),
      P ∈ filtration O U i ∧ Q ∈ filtration O U j ∧
        atPoint O x h P = a ∧ atPoint O x h Q = b := by
  obtain ⟨U,h,P,u,rfl⟩ := ha
  obtain ⟨V,g,Q,v,rfl⟩ := hb
  refine ⟨U ⊓ V,⟨h,g⟩,restrictOp O (U.infLELeft V) P,restrictOp O (U.infLERight V) Q,
    fun y => u (U.infLELeft V y),fun y => v (U.infLERight V y),?_,?_⟩
  · exact (operatorPresheaf O).germ_res_apply (U.infLELeft V) x ⟨h,g⟩ P
  · exact (operatorPresheaf O).germ_res_apply (U.infLERight V) x ⟨h,g⟩ Q

def orderAt : Order (St O x) where
  F k := {
    carrier := {a | localOrder O x k a}
    zero_mem' := ⟨⊤,trivial,0,(filtration _ _ _).zero_mem,map_zero (atPoint O x (U := ⊤) trivial)⟩
    add_mem' := by
      intro a b ha hb
      obtain ⟨U,h,P,Q,u,v,rfl,rfl⟩ := common O x ha hb
      exact ⟨U,h,P+Q,(filtration _ _ _).add_mem u v,map_add (atPoint O x h) P Q⟩
    neg_mem' := by
      rintro a ⟨U,h,P,u,rfl⟩
      exact ⟨U,h,-P,(filtration _ _ _).neg_mem u,map_neg (atPoint O x h) P⟩ }
  mono := by
    rintro i j hij a ⟨U,h,P,u,rfl⟩
    exact ⟨U,h,P,fun y => below_mono (by omega) (u y),rfl⟩
  low := by
    rintro k hk _ ⟨U,h,P,u,rfl⟩
    rw [filtration_negative O k hk] at u
    change P = 0 at u
    subst P
    exact map_zero (atPoint O x h)
  exh := by
    intro a
    obtain ⟨U,h,P,rfl⟩ := (operatorPresheaf O).exists_germ_eq a
    change operators O U at P
    obtain ⟨V,g,i,_,k,t⟩ := P.property ⟨x,h⟩
    exact ⟨k,V,g,restrictOp O i P,fun y => below_mono (by omega) (t y),
      (operatorPresheaf O).germ_res_apply i x g P⟩
  unit := by
    refine ⟨⊤,trivial,1,?_,map_one (atPoint O x (U := ⊤) trivial)⟩
    intro y
    change (1 : Action O y.val) ∈ below 1
    intro a
    change (1 : Action O y.val) * AddMonoid.End.mulLeft a - AddMonoid.End.mulLeft a * 1 = 0
    rw [one_mul,mul_one,sub_self]
  mul := by
    intro i j a b ha hb
    obtain ⟨U,h,P,Q,u,v,rfl,rfl⟩ := common O x ha hb
    exact ⟨U,h,P*Q,filtration_mul O u v,map_mul (atPoint O x h) P Q⟩
  drop := by
    intro i j a b ha hb
    obtain ⟨U,h,P,Q,u,v,rfl,rfl⟩ := common O x ha hb
    refine ⟨U,h,P*Q-Q*P,(Symbols.orderDrop O U i j ⟨P,u⟩ ⟨Q,v⟩).1,?_⟩
    change atPoint O x h (P*Q-Q*P) = _
    rw [map_sub,map_mul,map_mul]
end

theorem filteredResolution : expected.{u} := by
  intro X A O x
  exact ⟨orderAt O x,fun _ _ => Iff.rfl,resolve _⟩

end JointExpansions.AN19.Filtered
