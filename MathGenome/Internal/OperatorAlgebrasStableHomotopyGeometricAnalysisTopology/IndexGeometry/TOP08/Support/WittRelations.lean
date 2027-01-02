import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.WittRelations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace IndexGeometry.TOP08.Witt
universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {S : Submodule K V} {x y : V}
  {a b : Line K} {l r : List (Line K)}

@[simp] lemma mem_perp : y ∈ perp B S x ↔ y ∈ S ∧ B x y = 0 := Iff.rfl

lemma project (hx : x ∈ S) (ha : B x x ≠ 0) (hy : y ∈ S) :
    ∃ t : K, ∃ z ∈ perp B S x, y = t • x + z := by
  refine ⟨B x y / B x x, _, mem_perp.mpr ⟨S.sub_mem hy (S.smul_mem _ hx), ?_⟩,
    (add_sub_cancel _ _).symm⟩
  simp [ha]

theorem transport : TransportSpec.{u,v} := by
  intro K _ V _ _ M _ _ B C e l h
  suffices ∀ S l, Diag B S l → ∀ T : Submodule K M,
      (∀ x, e x ∈ T ↔ x ∈ S) → Diag C T l from
    this _ _ h _ (by simp)
  intro S l d
  induction d with
  | nil =>
    intro T ht
    have : T = ⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      have hx := (ht x).mp hy
      simp at hx
      simp [hx]
    rw [this]
    exact .nil
  | @cons S x a l hx ha _ ih =>
    intro T ht
    exact .cons ((ht x).mpr hx) (by rw [e.map_app, ha])
      (ih _ (by simp [ht]))

theorem diagonalization : DiagonalizationSpec.{u,v} := by
  intro K _ _ V _ _ _ B hs hn
  suffices ∀ S : Submodule K V, (∀ x ∈ S, (∀ y ∈ S, B x y = 0) → x = 0) →
      ∃ l, Diag B S l from this ⊤ fun x _ h => hn.1 x fun y => h y trivial
  intro S
  induction S using (measure (fun T : Submodule K V => Module.finrank K T)).wf.induction with
  | h S ih =>
    intro nd
    by_cases h : ∃ x ∈ S, B x x ≠ 0
    · obtain ⟨x,hx,ha⟩ := h
      have lt : perp B S x < S :=
        lt_of_le_not_ge inf_le_left fun he => ha (mem_perp.mp (he hx)).2
      obtain ⟨l,d⟩ := ih _ (Submodule.finrank_lt_finrank_of_lt lt) (by
        intro z hz hz'
        apply nd z hz.1
        intro y hy
        obtain ⟨t,w,hw,rfl⟩ := project hx ha hy
        have ez : B z x = 0 := (hs.eq z x).trans hz.2
        simp [ez, hz' w hw])
      exact ⟨_, .cons (a := ⟨_,ha⟩) hx rfl d⟩
    · push Not at h
      have : S = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        apply nd x hx
        intro y hy
        have eq := h _ (S.add_mem hx hy)
        simp [h x hx, h y hy, hs.eq y x, ← two_mul, two_ne_zero] at eq
        exact eq
      rw [this]
      exact ⟨_, .nil⟩

lemma swapRel (a b : Line K) (l : List (Line K)) :
    Related (a :: b :: l) (b :: a :: l) :=
  Closure.add [] l (.move (Relation.swap a b))

lemma liftRel (a : Line K) (h : Related l r) : Related (a :: l) (a :: r) := by
  simpa using Closure.add [a] [] h

lemma flipPerp (B : LinearMap.BilinForm K V) (S : Submodule K V) (x y : V) :
    perp B (perp B S x) y = perp B (perp B S y) x := by
  ext
  simp [and_assoc, and_left_comm, and_comm]

lemma scaled (ha : B x x = a.val) {t : K} (ht : t ≠ 0) :
    ∃ c : Line K, B (t • x) (t • x) = c.val ∧ Relation [a] [c] ∧
      perp B S (t • x) = perp B S x := by
  refine ⟨⟨_,mul_ne_zero a.property (pow_ne_zero 2 ht)⟩, ?_, .square _ _ t rfl, ?_⟩
  · simp [ha]; ring
  · ext; simp [ht]

lemma normAdd (hs : B.IsSymm) (h : B x y = 0) :
    B (x+y) (x+y) = B x x + B y y := by simp [hs.eq y x, h]

lemma rotate (hs : B.IsSymm) (hx : x ∈ S) (hy : y ∈ perp B S x)
    (ha : B x x = a.val) (hb : B y y = b.val) (hn : a.val + b.val ≠ 0)
    (dl : Diag B (perp B (perp B S x) y) l) :
    ∃ c d : Line K, c.val = a.val + b.val ∧ d.val = a.val * b.val * (a.val + b.val) ∧ B (x+y) (x+y) = c.val ∧
      Diag B (perp B S (x+y)) (d :: l) := by
  have exy : B x y = 0 := hy.2
  have eyx := (hs.eq y x).trans exy
  let z := b.val • x - a.val • y
  have hz : z ∈ perp B S (x+y) := by
    refine mem_perp.mpr ⟨S.sub_mem (S.smul_mem _ hx) (S.smul_mem _ hy.1), ?_⟩
    simp [z, ha,hb,exy,eyx,mul_comm]
  have eq : perp B (perp B S (x+y)) z = perp B (perp B S x) y := by
    ext w
    simp only [mem_perp, z, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨⟨hw,h⟩,g⟩
      have e : B x w = 0 := by
        apply (mul_eq_zero.mp (show (a.val + b.val) * B x w = 0 by
          linear_combination a.val * h + g)).resolve_left hn
      exact ⟨⟨hw,e⟩,by simpa [e] using h⟩
    · rintro ⟨⟨hw,e⟩,g⟩
      simp [hw,e,g]
  refine ⟨⟨_,hn⟩, ⟨_,mul_ne_zero (mul_ne_zero a.property b.property) hn⟩,
    rfl, rfl, by rw [normAdd hs exy, ha,hb],
    .cons hz ?_ (eq.symm ▸ dl)⟩
  simp [z,ha,hb,exy,eyx]
  ring

/-- Move a nonzero coordinate to the front and absorb its coefficient. -/
lemma active (hs : B.IsSymm) (dl : Diag B S l) (hy : y ∈ S) (hne : y ≠ 0) :
    ∃ x ∈ S, ∃ a r, B x x = a.val ∧ Diag B (perp B S x) r ∧ Related l (a :: r) ∧
      r.length < l.length ∧ ∃ z ∈ perp B S x, y = x + z := by
  induction dl with
  | nil => exact (hne (by simpa using hy)).elim
  | @cons S u b l hu hb dl ih =>
    obtain ⟨t,z,hz,e⟩ := project hu (hb ▸ b.property : B u u ≠ 0) hy
    by_cases ht : t = 0
    · simp [ht] at e
      subst z
      obtain ⟨x,hx,a,r,ha,d,hrel,lt,w,hw,eq⟩ := ih hz
      rw [flipPerp] at d
      have ux : B u x = 0 := hx.2
      exact ⟨x,hx.1,a,b::r,ha,.cons (x := u) (mem_perp.mpr ⟨hu,(hs.eq x u).trans ux⟩) hb d,
        (liftRel b hrel).trans (swapRel _ _ _), by simpa using lt,
        w,mem_perp.mpr ⟨hw.1.1,hw.2⟩,eq⟩
    · obtain ⟨c,hc,hrel,eq⟩ := scaled (S := S) hb ht
      exact ⟨_,S.smul_mem t hu,c,l,hc,eq.symm ▸ dl,Closure.add [] l (.move hrel),
        by simp,z,eq.symm ▸ hz,e⟩

lemma headSwap (hs : B.IsSymm) (hx : x ∈ S) (ha : B x x = a.val)
    (hy : y ∈ perp B S x) (d : Diag B (perp B (perp B S x) y) l) :
    Diag B (perp B S y) (a :: l) := by
  rw [flipPerp] at d
  exact .cons (x := x) (mem_perp.mpr ⟨hx,(hs.eq y x).trans hy.2⟩) ha d

variable [NeZero (2 : K)]

lemma extractHead (hs : B.IsSymm) (dl : Diag B S l) (hy : y ∈ S) (hn : B y y ≠ 0) :
    ∃ a r, B y y = a.val ∧ Diag B (perp B S y) r ∧ Related l (a :: r) ∧ r.length < l.length := by
  induction l using (measure List.length).wf.induction generalizing S y with
  | h l ih =>
    have finish : ∀ (x z : V) (a : Line K) (r : List (Line K)), x ∈ S →
        B x x = a.val → Diag B (perp B S x) r → Related l (a :: r) →
        r.length < l.length → z ∈ perp B S x → y = x + z →
        (z = 0 ∨ B z z ≠ 0) →
        ∃ c q, B y y = c.val ∧ Diag B (perp B S y) q ∧ Related l (c :: q) ∧ q.length < l.length := by
      intro x z a r hx ha dr rel lt hz e h
      subst y
      rcases h with h|h
      · rw [h, add_zero]
        exact ⟨_,_,ha,dr,rel,lt⟩
      obtain ⟨b,q,hb,dq,rq,lqr⟩ := ih r lt dr hz h
      rw [normAdd hs hz.2, ha,hb] at hn
      obtain ⟨c,d,e,f,hc,dd⟩ := rotate hs hx hz ha hb hn dq
      exact ⟨_,_,hc,dd,rel.trans ((liftRel _ rq).trans (Closure.add [] q (.move (Relation.binary _ _ _ _ e f)))), by simp; omega⟩
    obtain ⟨x,hx,a,r,ha,dr,rel,lt,z,hz,e⟩ :=
      active hs dl hy (by rintro rfl; simp at hn)
    by_cases good : z = 0 ∨ B z z ≠ 0
    · exact finish _ _ _ _ hx ha dr rel lt hz e good
    push Not at good
    obtain ⟨v,hv,b,q,hb,dq,rq,lq,w,hw,ez⟩ := active hs dr hz good.1
    have sum := good.2
    rw [ez,normAdd hs hw.2,hb] at sum
    have nw : B w w ≠ 0 := fun h => b.property (by simpa [h] using sum)
    have xw : B x w = 0 := hw.1.2
    have xv : B x v = 0 := hv.2
    by_cases h : B (x+w) (x+w) ≠ 0
    · refine finish v (x+w) b (a::q) hv.1 hb (headSwap hs hx ha hv dq)
        (rel.trans ((liftRel a rq).trans (swapRel _ _ _)))
        (by simp; omega) ?_ (by rw [e,ez,add_left_comm]) (.inr h)
      exact (perp B S v).add_mem (mem_perp.mpr ⟨hx,(hs.eq _ _).trans xv⟩)
        (mem_perp.mpr ⟨hw.1.1,hw.2⟩)
    push Not at h
    rw [normAdd hs xw,ha] at h
    have h' : B (x+v) (x+v) ≠ 0 := by
      rw [normAdd hs xv,ha,hb]
      intro bad
      apply a.property
      apply (mul_eq_zero.mp (show (2:K) * a.val = 0 by
        linear_combination h - sum + bad)).resolve_left two_ne_zero
    obtain ⟨c,t,hc,dt,qt,ltq⟩ := ih q (Nat.lt_trans lq lt) dq hw nw
    have dw := headSwap hs (S := perp B S x) hv hb hw dt
    have tail := headSwap hs hx ha hw.1 dw
    have rel' := (rq.trans (liftRel b qt)).trans (swapRel _ _ _)
    refine finish w (x+v) c _ hw.1.1 hc tail
      (rel.trans ((liftRel a rel').trans (swapRel _ _ _))) ?_ ?_
      (by rw [e,ez,add_comm v,← add_assoc,add_comm x w,add_assoc]) (.inr h')
    · simp; omega
    · exact (perp B S w).add_mem (mem_perp.mpr ⟨hx,(hs.eq _ _).trans xw⟩)
        (mem_perp.mpr ⟨hv.1,(hs.eq _ _).trans hw.2⟩)

theorem comparison : ComparisonSpec.{u,v} := by
  intro K _ _ V _ _ B S l r hs dl dr
  induction dr generalizing l with
  | nil =>
    cases dl with
    | nil => exact .refl _
    | @cons _ x a l hx ha d =>
      have : x = 0 := by simpa using hx
      exact (a.property (by rw [← ha,this]; simp)).elim
  | @cons S x a r hx ha d ih =>
    obtain ⟨b,q,hb,dq,rel,_⟩ := extractHead hs dl hx (by rw [ha]; exact a.property)
    have : b = a := Subtype.ext (hb.symm.trans ha)
    subst b
    exact rel.trans (liftRel a (ih dq))

noncomputable def planeForm (a b : Line K) : LinearMap.BilinForm K (K × K) :=
  LinearMap.mk₂ K (fun x y : K × K => a.val*x.1*y.1 + b.val*x.2*y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

omit [NeZero (2 : K)] in
lemma planeData (a b : Line K) :
    let B := planeForm a b
    let x : K × K := (1,0)
    let y : K × K := (0,1)
    B.IsSymm ∧ B x x = a.val ∧ B y y = b.val ∧ y ∈ perp B ⊤ x ∧
      Diag B (perp B (perp B ⊤ x) y) [] := by
  dsimp only
  have ev (x y : K × K) : planeForm a b x y = a.val*x.1*y.1 + b.val*x.2*y.2 := rfl
  refine ⟨⟨by intros; simp only [ev]; ring⟩, by simp [ev], by simp [ev],
    by simp [ev], ?_⟩
  have e : perp (planeForm a b) (perp (planeForm a b) ⊤ (1,0)) (0,1) = ⊥ := by
    ext ⟨x,y⟩
    simp [ev,a.property,b.property,Prod.mk_eq_zero]
  rw [e]
  exact .nil

omit [NeZero (2 : K)] in
lemma sound (h : Relation l r) : Stable l r := by
  cases h with
  | opposite a => exact .move (.plane a)
  | square a c t hc =>
    obtain ⟨hs,ha,_,_,_⟩ := planeData a a
    have ht : t ≠ 0 := by rintro rfl; exact c.property (by simp [hc])
    let S := perp (planeForm a a) ⊤ (0,1)
    have hx : ((1,0) : K × K) ∈ S :=
      mem_perp.mpr ⟨trivial,(hs.eq _ _).trans (planeData a a).2.2.2.1.2⟩
    have d : Diag (planeForm a a) (perp (planeForm a a) S (1,0)) [] := by
      unfold S
      rw [flipPerp]
      exact (planeData a a).2.2.2.2
    obtain ⟨b,hb,_,eq⟩ := scaled (S := S) ha ht
    have : b = c := Subtype.ext (by rw [← hb,hc]; simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,ha]; ring)
    subst b
    exact .move (.basis hs (.cons hx ha d) (.cons (S.smul_mem t hx) hb (eq.symm ▸ d)))
  | swap a b =>
    obtain ⟨hs,ha,hb,hy,d⟩ := planeData a b
    exact .move (.basis hs (.cons (Submodule.mem_top) ha (.cons hy hb d))
      (.cons hy.1 hb (headSwap hs (Submodule.mem_top) ha hy d)))
  | binary a b c d hc hd =>
    obtain ⟨hs,ha,hb,hy,dq⟩ := planeData a b
    obtain ⟨c',d',e,f,hc',dd⟩ := rotate hs (Submodule.mem_top) hy ha hb
      (by rw [← hc]; exact c.property) dq
    have : c' = c := Subtype.ext (e.trans hc.symm)
    subst c'
    have : d' = d := Subtype.ext (f.trans hd.symm)
    subst d'
    exact .move (.basis hs (.cons (Submodule.mem_top) ha (.cons hy hb dq))
      (.cons (Submodule.mem_top) hc' dd))

omit [NeZero (2 : K)] in
lemma extend {R T : List (Line K) → List (Line K) → Prop}
    (h : ∀ {p q}, R p q → Closure T p q) (d : Closure R l r) : Closure T l r := by
  induction d with
  | refl => exact .refl _
  | move m => exact h m
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | add p q _ ih => exact .add p q ih

theorem presentation : PresentationSpec.{u} := by
  intro K _ _ l r
  constructor
  · apply extend
    intro p q m
    cases m with
    | basis hs dl dr => exact comparison hs dl dr
    | plane a => exact .move (.opposite a)
  · exact extend sound

omit [NeZero (2 : K)] in
lemma commute (l r : List (Line K)) : Related (l ++ r) (r ++ l) := by
  have shift (a : Line K) (s t : List (Line K)) :
      Related (a :: (s ++ t)) (s ++ a :: t) := by
    induction s with
    | nil => exact .refl _
    | cons b s ih => exact (swapRel _ _ _).trans (liftRel b ih)
  induction l with
  | nil => simp; exact .refl _
  | cons a l ih => exact (liftRel a ih).trans (shift _ _ _)

theorem group : GroupSpec.{u} := by
  intro K _ _ l r
  refine ⟨(presentation _ _).mpr (commute _ _), (presentation _ _).mpr ?_⟩
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    have h : Related (l ++ opp a :: l.map opp) (opp a :: (l ++ l.map opp)) := by
      simpa using Closure.add [] (l.map opp) (commute l [opp a])
    exact (liftRel a h).trans ((liftRel a (liftRel _ ih)).trans (.move (.opposite a)))

/-- The split plane used for stabilization admits standard hyperbolic coordinates. -/
theorem hyperbolic (a : Line K) :
    ∃ e f : K × K, planeForm a (opp a) e e = 0 ∧ planeForm a (opp a) f f = 0 ∧
      planeForm a (opp a) e f = 1 ∧ ∀ z : K × K, ∃ s t : K, z = s • e + t • f := by
  have ha := a.property
  let c := (2 * a.val)⁻¹
  refine ⟨(1,1), (c,-c), ?_, ?_, ?_, ?_⟩
  · change a.val * 1 * 1 + -a.val * 1 * 1 = 0
    ring
  · change a.val * c * c + -a.val * (-c) * (-c) = 0
    ring
  · change a.val * 1 * c + -a.val * 1 * (-c) = 1
    unfold c
    field_simp
    ring
  · rintro ⟨x,y⟩
    refine ⟨(x+y)/2, a.val * (x-y), ?_⟩
    ext <;> simp [c] <;> field_simp <;> ring

omit [NeZero (2 : K)] in
/-- The recursive basis criterion forces nonsingularity on the whole subspace. -/
lemma separating (d : Diag B S l) (hx : x ∈ S) (h : ∀ y ∈ S, B y x = 0) : x = 0 := by
  induction d with
  | nil => simpa using hx
  | cons hy _ _ ih =>
    exact ih (mem_perp.mpr ⟨hx, h _ hy⟩) fun z hz => h z hz.1

section
omit [NeZero (2 : K)]

noncomputable def prepend (a : Line K) (B : LinearMap.BilinForm K V) :
    LinearMap.BilinForm K (K × V) :=
  LinearMap.mk₂ K (fun x y : K × V => a.val*x.1*y.1 + B x.2 y.2)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

lemma prepend_apply (a : Line K) (B : LinearMap.BilinForm K V) (x y : K × V) :
    prepend a B x y = a.val*x.1*y.1 + B x.2 y.2 := rfl

lemma prepend_diag (a : Line K) (d : Diag B S l) :
    Diag (prepend a B) (Submodule.prod ⊤ S) (a :: l) := by
  have lift : Diag (prepend a B) (Submodule.prod ⊥ S) l := by
    induction d with
    | nil =>
      rw [show (Submodule.prod (⊥ : Submodule K K) (⊥ : Submodule K V)) = ⊥ by
        ext ⟨t,x⟩; simp [Prod.mk_eq_zero]]
      exact .nil
    | @cons S x b r hx hb dr ih =>
      refine .cons (x := (0,x)) (by simp [hx]) (by simp [prepend_apply,hb]) ?_
      rwa [show perp (prepend a B) (Submodule.prod ⊥ S) (0,x) =
          Submodule.prod ⊥ (perp B S x) by
        ext ⟨t,y⟩; simp [prepend_apply,and_assoc]]
  refine .cons (x := (1,0)) (by simp) (by simp [prepend_apply]) ?_
  rwa [show perp (prepend a B) (Submodule.prod ⊤ S) (1,0) = Submodule.prod ⊥ S by
    ext ⟨t,y⟩; simp [prepend_apply,a.property,and_comm]]

/-- Every word is realized by a symmetric form on a finite-dimensional subspace. -/
theorem realize (l : List (Line K)) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : FiniteDimensional K M)
      (C : LinearMap.BilinForm K M) (T : Submodule K M), C.IsSymm ∧ Diag C T l := by
  induction l with
  | nil => exact ⟨K, inferInstance, inferInstance, inferInstance, 0, ⊥, ⟨by simp⟩, .nil⟩
  | cons a l ih =>
    obtain ⟨M,gm,mm,fm,C,T,hs,d⟩ := ih
    refine ⟨K × M, inferInstance, inferInstance, inferInstance, prepend a C, _,
      ⟨fun x y => ?_⟩, prepend_diag a d⟩
    rw [prepend_apply,prepend_apply,hs.eq x.2 y.2]
    ring
end
end IndexGeometry.TOP08.Witt
