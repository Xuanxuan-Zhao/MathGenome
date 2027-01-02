import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MargolisCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Milnor

noncomputable section
namespace IndexGeometry.TOP05.MargolisLine
open MargolisLineSpec
variable {p : ℕ} {A : Steenrod p} {M : Representation A}

private theorem eval_zero {I W : Type} [AddCommGroup W] [Module (ZMod p) W] (f : Vec p I →ₗ[ZMod p] W) (v : Vec p I)
    (h : ∀ i, v i ≠ 0 → f (basis p i) = 0) : f v = 0 := by
  rw [← Finsupp.sum_single v]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have e : Finsupp.single i (v i) = v i • basis p i := by
    simp [basis]
  rw [e, map_smul, h i (Finsupp.mem_support_iff.mp hi), smul_zero]

def LowerBound (R : Minimal M) (d a : ℤ) : Prop :=
  ∀ (s : ℕ) (g : (R.P s).G), d*s + a ≤ (R.P s).deg ((R.P s).idx (oneOp p,g))

variable {R : Minimal M} {d a : ℤ} {s : ℕ} {t : ℤ}

theorem term_bound (h : LowerBound R d a) (s : ℕ) (j : (R.P s).I) :
    d*s + a ≤ (R.P s).deg j := by
  obtain ⟨⟨i,g⟩,rfl⟩ := (R.P s).idx.surjective j
  rw [FreeTerm.degree]
  exact (h s g).trans (le_add_of_nonneg_left (Int.natCast_nonneg _))

theorem vanishes (h : LowerBound R d a) (ht : t < d*s + a) : Vanishes R s t := by
  intro f hf
  have e : f = 0 := by
    apply LinearMap.ext
    intro v
    exact eval_zero f v fun j _ => hf.1.1 j (ne_of_gt (ht.trans_le (term_bound h s j)))
  subst f
  cases s with
  | zero => rfl
  | succ s => exact ⟨0, ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl⟩

variable {B : Set (Op p)} {k : ℕ}

/-- In this range even the cochains agree. Additional operations have
degree at least k, so they cannot reach degree t from this term. -/
theorem extend_at (h : ∀ j, d*s + a ≤ (R.P s).deg j) (hb : Covers B k)
    (ht : t < d*s + a + k) {f} (hf : Cochain (R.P s) B t f) :
    Cochain (R.P s) Set.univ t f := by
  refine ⟨hf.1, fun i _ hi v => ?_⟩
  by_cases hk : i.1 < k
  · exact hf.2 i (hb i hk) hi v
  apply eval_zero (f.comp ((R.P s).act (basis p i))) v
  intro j _
  apply eval_zero f
  intro l hl
  apply hf.1
  rw [(R.P s).graded i j l hl]
  have hj := h j
  omega

theorem extend_cochain (h : LowerBound R d a) (hb : Covers B k)
    (ht : t < d*s + a + k) {f} (hf : Cochain (R.P s) B t f) :
    Cochain (R.P s) Set.univ t f :=
  extend_at (term_bound h s) hb ht hf

theorem restrict_iso (h : LowerBound R d a) (hb : Covers B k)
    (ht : t < d*s + a + k) (ht' : t < d*s + a + k - d) :
    RestrictionIso R B s t := by
  constructor
  · intro f _ hf
    cases s with
    | zero => exact hf
    | succ s =>
      obtain ⟨g,hg,e⟩ := hf
      refine ⟨g, extend_cochain h hb ?_ hg, e⟩
      rw [Nat.cast_succ, mul_add, mul_one] at ht'
      omega
  · intro f hf
    refine ⟨f, ⟨extend_cochain h hb ht hf.1, hf.2⟩, ?_⟩
    rw [sub_self]
    cases s with
    | zero => rfl
    | succ s => exact ⟨0, ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩, rfl⟩

theorem approximation (h : LowerBound R d a) (c : ℤ) :
    ∃ k : ℕ, ∀ B, Covers B k → ∀ s : ℕ, ∀ t : ℤ,
      t < d*s + c → RestrictionIso R B s t := by
  refine ⟨(c-a).toNat + (c-a+d).toNat, fun B hb s t ht => ?_⟩
  apply restrict_iso h hb <;> omega

theorem op_zero (hp : p.Prime) (i : Op p) (hi : i.1 = 0) : i = oneOp p := by
  rcases i with ⟨d, ⟨x,y⟩, hx, _, _, _, e⟩
  change d = 0 at hi
  cases hi
  change (x.map (MilnorSpec.xiDeg p)).sum + (y.map (MilnorSpec.tauDeg p)).sum = 0 at e
  have power : ∀ k : ℕ, 0 < k → 1 < p^k := by
    intro k hk
    exact one_lt_pow₀ hp.one_lt (by omega)
  cases x with
  | cons i l =>
    have h := power i (hx i (by simp))
    simp only [List.map_cons, List.sum_cons, MilnorSpec.xiDeg] at e
    split at e
    · subst p
      omega
    · omega
  | nil =>
    cases y with
    | nil => rfl
    | cons j l =>
      have h := Nat.pow_pos hp.pos (n := j)
      simp only [List.map_cons, List.sum_cons, MilnorSpec.tauDeg] at e
      omega

theorem minimal_kills (hp : p.Prime) {f} (hf : Cochain (R.P s) Set.univ t f)
    (v : V (R.P (s+1)).toRepresentation) : f ((R.d s).f v) = 0 := by
  apply eval_zero
  intro j hj
  obtain ⟨⟨i,g⟩,rfl⟩ := (R.P s).idx.surjective j
  by_cases hi : i.1 = 0
  · rw [op_zero hp i hi] at hj
    exact (hj (R.minimal s v g)).elim
  rw [← (R.P s).translate]
  exact hf.2 i (Set.mem_univ i) (Nat.pos_of_ne_zero hi) _

theorem boundary_zero (hp : p.Prime) {f} (hf : Boundary R Set.univ t s f) : f = 0 := by
  cases s with
  | zero => exact hf
  | succ s =>
    obtain ⟨g,hg,rfl⟩ := hf
    exact LinearMap.ext (minimal_kills hp hg)

theorem generator_cycle (R : Minimal M) (s : ℕ) (g : (R.P s).G) :
    let j := (R.P s).idx (oneOp p,g)
    Cycle R Set.univ s ((R.P s).deg j) (Finsupp.lapply j) := by
  intro j
  refine ⟨⟨?_, ?_⟩, fun v => R.minimal s v g⟩
  · intro l hl
    have h : l ≠ j := fun e => hl (congrArg _ e)
    simp [basis, Ne.symm h]
  · intro i _ hi v
    let P := R.P s
    let f : V P.toRepresentation →ₗ[ZMod p] ZMod p := Finsupp.lapply j
    apply eval_zero (f.comp (P.act (basis p i))) v
    intro l _
    obtain ⟨⟨b,u⟩,rfl⟩ := P.idx.surjective l
    rw [LinearMap.comp_apply, ← P.translate, ← P.assoc]
    let y := basis p (P.idx (oneOp p,u))
    apply eval_zero (f.comp (P.act.flip y)) (A.mul (basis p i) (basis p b))
    intro m hm
    have hd := A.graded i b m hm
    have hne : P.idx (m,u) ≠ j := by
      intro he
      have em : m = oneOp p := congrArg Prod.fst (P.idx.injective he)
      rw [em] at hd
      change 0 = i.1 + b.1 at hd
      omega
    change f (P.act (basis p m) (basis p (P.idx (oneOp p,u)))) = 0
    rw [P.translate]
    simp [f, basis, Ne.symm hne]

theorem bound_of_vanishing (hp : p.Prime)
    (h : ∀ s : ℕ, ∀ t : ℤ, t < d*s + a → Vanishes R s t) : LowerBound R d a := by
  have : Fact p.Prime := ⟨hp⟩
  intro s g
  by_contra! ht
  have e := boundary_zero hp (h s _ ht _ (generator_cycle R s g))
  have he := LinearMap.congr_fun e (basis p ((R.P s).idx (oneOp p,g)))
  simp [basis] at he

/-- Transfer a line from just one finite stage. Only the preceding term
of the resolution needs to be controlled at each induction step. -/
theorem transfer (hp : p.Prime) (hb : Covers B k) (hk : d ≤ k)
    (h : ∀ s : ℕ, ∀ t : ℤ, t < d*s + a → ∀ f, Cycle R B s t f → Boundary R B t s f) :
    LowerBound R d a := by
  have : Fact p.Prime := ⟨hp⟩
  intro s
  induction s with
  | zero =>
    intro g
    by_contra! ht
    have hc := generator_cycle R 0 g
    have e := h 0 _ ht _ ⟨⟨hc.1.1, fun i _ => hc.1.2 i (Set.mem_univ i)⟩, hc.2⟩
    change Finsupp.lapply _ = (0 : V (R.P 0).toRepresentation →ₗ[ZMod p] ZMod p) at e
    have he := LinearMap.congr_fun e (basis p ((R.P 0).idx (oneOp p,g)))
    simp [basis] at he
  | succ s ih =>
    have hterm : ∀ j, d*s + a ≤ (R.P s).deg j := by
      intro j
      obtain ⟨⟨i,g⟩,rfl⟩ := (R.P s).idx.surjective j
      rw [FreeTerm.degree]
      exact (ih g).trans (le_add_of_nonneg_left (Int.natCast_nonneg _))
    intro g
    by_contra! ht
    have hc := generator_cycle R (s+1) g
    obtain ⟨f,hf,e⟩ := h (s+1) _ ht _ ⟨⟨hc.1.1, fun i _ => hc.1.2 i (Set.mem_univ i)⟩, hc.2⟩
    rw [Nat.cast_succ, mul_add, mul_one] at ht
    have hext := extend_at hterm hb (by omega) hf
    have he := LinearMap.congr_fun e (basis p ((R.P (s+1)).idx (oneOp p,g)))
    rw [LinearMap.comp_apply, minimal_kills hp hext] at he
    simp [basis] at he

/-- The power-operation cutoff of Miller and Wilkerson, Main Theorem (ii).
For odd primes it can require fewer tests. -/
theorem tests_of_margolis {D : ℕ} (hp : p.Prime) (h : Margolis M D) : Tests M D := by
  intro i r hi
  rcases hi with ⟨hi,hpwr⟩ | ⟨hi,hq⟩
  · have := Nat.mul_le_mul_right i.1 hp.two_le
    exact h i (by omega) r (.inl hpwr)
  · exact h i hi r (.inr hq)

namespace Resolution
open scoped Classical
open Submodule
variable {I J G : Type}

@[simp] theorem lin_basis {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    (u : I → W) (i : I) : lin u (basis p i) = u i := by simp [lin, basis]

theorem on_basis {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    {f g : Vec p I →ₗ[ZMod p] W} (h : ∀ i, f (basis p i) = g (basis p i)) (v : Vec p I) :
    f v = g v := by
  suffices f = g by rw [this]
  apply Finsupp.lhom_ext
  intro i c
  have e : Finsupp.single i c = c • basis p i := by simp [basis]
  rw [e, map_smul, map_smul, h]

def col (g : G) : Alg p →ₗ[ZMod p] Vec p (Op p × G) :=
  lin fun i => basis p (i,g)

def reg (A : Steenrod p) (G : Type) :
    Alg p →ₗ[ZMod p] Vec p (Op p × G) →ₗ[ZMod p] Vec p (Op p × G) :=
  (lin (p := p) fun j : Op p × G => (col j.2).comp (A.mul.flip (basis p j.1))).flip

theorem reg_basis (A : Steenrod p) (i : Op p) (g : G) (x : Alg p) :
    reg A G x (basis p (i,g)) = col g (A.mul x (basis p i)) := by
  simp [reg]

theorem reg_col (A : Steenrod p) (g : G) (x y : Alg p) :
    reg A G x (col g y) = col g (A.mul x y) := by
  apply on_basis (f := (reg A G x).comp (col g)) (g := (col g).comp (A.mul x)) _ y
  intro i
  simp [col, reg_basis]

theorem col_apply (g h : G) (i : Op p) (x : Alg p) :
    col g x (i,h) = if h = g then x i else 0 := by
  by_cases e : h = g
  · subst h
    rw [ite_eq_left rfl]
    apply on_basis (f := (Finsupp.lapply (i,g)).comp (col g)) (g := Finsupp.lapply i) _ x
    intro j
    simp [col, basis, Finsupp.single_apply]
  · rw [ite_eq_right e]
    apply eval_zero ((Finsupp.lapply (i,h)).comp (col g)) x
    intro j _
    simp [col, basis, e]

def freeTerm (A : Steenrod p) (w : G → ℤ) : FreeTerm A where
  I := Op p × G
  deg j := j.1.1 + w j.2
  act := reg A G
  unit v := by
    apply on_basis (g := LinearMap.id) _ v
    rintro ⟨i,g⟩
    rw [reg_basis, (A.unit _).1]
    simp [col]
  assoc x y v := by
    apply on_basis (g := (reg A G x).comp (reg A G y)) _ v
    rintro ⟨i,g⟩
    rw [LinearMap.comp_apply, reg_basis, reg_basis, reg_col, A.assoc]
  graded := by
    rintro i ⟨j,g⟩ ⟨k,h⟩
    rw [reg_basis, col_apply]
    split
    · next e =>
        subst h
        intro hn
        simp only [A.graded i j k hn, Nat.cast_add, add_assoc]
    · simp
  G := G
  idx := Equiv.refl _
  translate i g := by
    change reg A G _ (basis p (oneOp p,g)) = _
    rw [reg_basis, (A.unit _).2]
    simp [col]
  degree i g := by simp [oneOp]

def hom (M : Representation A) (t : ℤ) (x : V M) : Prop :=
  ∀ j, x j ≠ 0 → M.deg j = t

theorem act_hom {v : V M} (hv : hom M t v) (i : Op p) :
    hom M (i.1+t) (M.act (basis p i) v) := by
  intro j hj
  by_contra h
  apply hj
  apply eval_zero ((Finsupp.lapply j).comp (M.act (basis p i))) v
  intro k hk
  by_contra he
  exact h ((M.graded i k j he).trans (congrArg _ (hv k hk)))

def extend (w : G → ℤ) (u : G → V M) (hu : ∀ g, hom M (w g) (u g)) :
    Map (freeTerm A w).toRepresentation M where
  f := lin fun j : Op p × G => M.act (basis p j.1) (u j.2)
  equivariant x v := by
    let F := lin (p := p) fun j : Op p × G => M.act (basis p j.1) (u j.2)
    apply on_basis (f := F.comp (reg A G x)) (g := (M.act x).comp F) _ v
    rintro ⟨i,g⟩
    rw [LinearMap.comp_apply, reg_basis, LinearMap.comp_apply, lin_basis]
    change F (col g _) = M.act x (M.act (basis p i) (u g))
    rw [← M.assoc]
    apply on_basis (f := F.comp (col g)) (g := M.act.flip (u g)) _ (A.mul x (basis p i))
    intro j
    simp [F,col]
  graded := by
    rintro ⟨i,g⟩ j
    erw [lin_basis]
    exact act_hom (hu g) i j

theorem part_apply (v : V M) (j : M.I) :
    part M t v j = if M.deg j = t then v j else 0 := by
  by_cases h : M.deg j = t
  · rw [ite_eq_left h]
    apply on_basis (f := (Finsupp.lapply j).comp (part M t)) (g := Finsupp.lapply j) _ v
    intro i
    by_cases e : j = i
    · subst i; simp [part,h]
    · simp [part, apply_ite, basis, e]
  · rw [ite_eq_right h]
    apply eval_zero ((Finsupp.lapply j).comp (part M t)) v
    intro i _
    by_cases e : j = i
    · subst i; simp [part,h]
    · simp [part, apply_ite, basis, e]

theorem part_hom (v : V M) : hom M t (part M t v) := by
  intro i hi
  by_contra h
  exact hi (by rw [part_apply, ite_eq_right h])

theorem part_of_hom {v : V M} {q : ℤ} (hv : hom M q v) (t : ℤ) :
    part M t v = if q = t then v else 0 := by
  ext i
  rw [part_apply]
  by_cases h : v i = 0
  · split_ifs <;> simp [h]
  · rw [hv i h]
    split <;> simp

theorem decompose (v : V M) :
    ∑ t ∈ v.support.image M.deg, part M t v = v := by
  ext j
  rw [Finsupp.finsetSum_apply]
  simp only [part_apply, Finset.sum_ite_eq]
  split
  · rfl
  · next h =>
      exact Eq.symm (by_contra fun e => h (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr e)))

structure Stable (M : Representation A) where
  K : Submodule (ZMod p) (V M)
  parts : ∀ t v, v ∈ K → part M t v ∈ K
  acts : ∀ x v, v ∈ K → M.act x v ∈ K

def kernel {N : Representation A} (F : Map M N) : Stable M where
  K := LinearMap.ker F.f
  parts t v hv := by
    have eq : F.f (part M t v) = part N t (F.f v) := by
      apply on_basis (f := F.f.comp (part M t)) (g := (part N t).comp F.f) _ v
      intro i
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        part_of_hom (show hom N (M.deg i) (F.f (basis p i)) from F.graded i)]
      by_cases hi : M.deg i = t <;> simp [part,hi]
    rw [LinearMap.mem_ker, eq, LinearMap.mem_ker.mp hv, map_zero]
  acts x v hv := by
    rw [LinearMap.mem_ker, F.equivariant, LinearMap.mem_ker.mp hv, map_zero]

variable (S : Stable M)

abbrev HVec := {z : ℤ × V M // z.2 ∈ S.K ∧ hom M z.1 z.2}

def positive : Set (V M) :=
  {v | ∃ (i : Op p) (z : HVec S), 0 < i.1 ∧ M.act (basis p i) z.val.2 = v}

def D := span (ZMod p) (positive S)

def qv (z : HVec S) := (D S).mkQ z.val.2

structure Generators where
  J : Type
  gen : J → HVec S
  indep : LinearIndependent (ZMod p) (qv S ∘ gen)
  spans : span (ZMod p) (Set.range (qv S ∘ gen)) = span (ZMod p) (Set.range (qv S))

def generators [Fact p.Prime] : Generators S :=
  Classical.choice (by
    obtain ⟨J,g,_,h,h'⟩ := exists_linearIndependent' (ZMod p) (qv S)
    exact ⟨⟨J,g,h',h⟩⟩)

variable {S} (U : Generators S)

def weight (j : U.J) := (U.gen j).val.1

def cover := extend (weight U) (fun j => (U.gen j).val.2) (fun j => (U.gen j).property.2)

theorem cover_basis (i : Op p) (j : U.J) :
    (cover U).f (basis p (i,j)) = M.act (basis p i) (U.gen j).val.2 :=
  lin_basis (fun z : Op p × U.J => M.act (basis p z.1) (U.gen z.2).val.2) (i,j)

theorem cover_le : LinearMap.range (cover U).f ≤ S.K := by
  rintro _ ⟨v,rfl⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact S.K.add_mem hx hy
  | single a b =>
    obtain ⟨i,j⟩ := a
    have he : Finsupp.single (i,j) b = b • basis p (i,j) := by simp [basis]
    erw [he, map_smul, cover_basis]
    exact S.K.smul_mem _ (S.acts _ _ (U.gen j).property.1)

theorem modulo (z : HVec S) : ∃ v, z.val.2 - (cover U).f v ∈ D S := by
  have h : span (ZMod p) (Set.range (qv S ∘ U.gen)) ≤
      LinearMap.range ((D S).mkQ.comp (cover U).f) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨basis p (oneOp p,j), ?_⟩
    rw [LinearMap.comp_apply, cover_basis, M.unit]
    rfl
  rw [U.spans] at h
  obtain ⟨v,hv⟩ := h (subset_span (Set.mem_range_self z))
  refine ⟨v, ?_⟩
  change (D S).mkQ ((cover U).f v) = (D S).mkQ z.val.2 at hv
  rw [← Submodule.Quotient.mk_eq_zero]
  change (D S).mkQ _ = 0
  rw [map_sub, hv, sub_self]

def bounded (M : Representation A) (m : ℤ) := ∀ i, m ≤ M.deg i
variable {m : ℤ}

theorem hom_zero (hb : bounded M m) {v : V M} (hv : hom M t v) (ht : t < m) :
    v = 0 := by
  ext i
  by_contra h
  exact ht.not_ge ((hb i).trans_eq (hv i h))

theorem bounded_free [Fact p.Prime] (hb : bounded M m) :
    bounded (freeTerm A (weight U)).toRepresentation m := by
  rintro ⟨i,j⟩
  change m ≤ (i.1:ℤ) + weight U j
  apply le_add_of_nonneg_of_le (by omega)
  by_contra! h
  have e := hom_zero hb (U.gen j).property.2 h
  apply U.indep.ne_zero j
  change (D S).mkQ (U.gen j).val.2 = 0
  rw [e,map_zero]

theorem in_range (hb : bounded M m) (z : HVec S) :
    z.val.2 ∈ LinearMap.range (cover U).f := by
  let T := LinearMap.range (cover U).f
  have aux : ∀ n : ℕ, ∀ z : HVec S, z.val.1 < m + n → z.val.2 ∈ T := by
    intro n
    induction n with
    | zero =>
      intro z hz
      rw [hom_zero hb z.property.2 (by omega)]
      exact T.zero_mem
    | succ n ih =>
      intro z hz
      obtain ⟨v,hv⟩ := modulo U z
      have hd : ∀ x ∈ D S, part M z.val.1 x ∈ T := by
        intro x hx
        induction hx using Submodule.span_induction with
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact T.add_mem hx hy
        | smul c x _ hx => rw [map_smul]; exact T.smul_mem c hx
        | mem x hx =>
          obtain ⟨i,y,hi,rfl⟩ := hx
          rw [part_of_hom (act_hom y.property.2 i)]
          split
          · obtain ⟨u,hu⟩ := ih y (by omega)
            exact ⟨(freeTerm A (weight U)).act (basis p i) u, by
              rw [(cover U).equivariant, hu]⟩
          · exact T.zero_mem
      have hx := hd _ hv
      rw [map_sub, part_of_hom z.property.2, ite_eq_left rfl] at hx
      have hp : part M z.val.1 ((cover U).f v) ∈ T := by
        refine ⟨part _ z.val.1 v, ?_⟩
        let F := cover U
        apply on_basis (f := F.f.comp (part _ z.val.1)) (g := (part M z.val.1).comp F.f) _ v
        intro i
        rw [LinearMap.comp_apply, LinearMap.comp_apply,
          part_of_hom (show hom M _ (F.f (basis p i)) from F.graded i)]
        simp only [part,lin_basis]
        split <;> simp
      simpa using T.add_mem hx hp
  exact aux (z.val.1-m+1).toNat z (by omega)

theorem cover_range (hb : bounded M m) : LinearMap.range (cover U).f = S.K := by
  apply le_antisymm (cover_le U)
  intro v hv
  rw [← decompose (M := M) v]
  exact Submodule.sum_mem _ fun t _ => in_range U hb ⟨(t,v |> part M t), S.parts t v hv, part_hom v⟩

def proj (G : Type) (p : ℕ) : Vec p (Op p × G) →ₗ[ZMod p] Vec p G :=
  lin fun j => if j.1 = oneOp p then basis p j.2 else 0

theorem proj_apply (v : Vec p (Op p × G)) (g : G) :
    proj G p v g = v (oneOp p,g) := by
  apply on_basis (f := (Finsupp.lapply g).comp (proj G p))
    (g := Finsupp.lapply (oneOp p,g)) _ v
  rintro ⟨i,j⟩
  simp only [LinearMap.comp_apply, proj, lin_basis]
  by_cases e : i = oneOp p
  · subst i; simp [basis,Finsupp.single_apply]
  · simp [basis,e,Ne.symm e]

theorem relation (hp : p.Prime) {v : Vec p (Op p × U.J)}
    (hv : (cover U).f v = 0) (g : U.J) : v (oneOp p,g) = 0 := by
  have eq : lin (p := p) (qv S ∘ U.gen) (proj U.J p v) = (D S).mkQ ((cover U).f v) := by
    apply on_basis (f := (lin (p := p) (qv S ∘ U.gen)).comp (proj U.J p))
      (g := (D S).mkQ.comp (cover U).f) _ v
    rintro ⟨i,j⟩
    erw [LinearMap.comp_apply, LinearMap.comp_apply, cover_basis]
    simp only [proj, lin_basis]
    split
    · next h =>
        rw [h,lin_basis,M.unit]
        rfl
    · next h =>
        rw [map_zero]
        symm
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact subset_span (show _ ∈ positive S from
          ⟨i,U.gen j,Nat.pos_of_ne_zero (fun hi => h (op_zero hp i hi)),rfl⟩)
  have e : proj U.J p v = 0 := by
    apply U.indep
    rw [hv,map_zero] at eq
    exact eq.trans (map_zero _).symm
  rw [← proj_apply,e]
  rfl

structure Stage (A : Steenrod p) (m : ℤ) where
  N : Representation A
  sub : Stable N
  low : bounded N m

variable [Fact p.Prime]

def Stage.term (X : Stage A m) := freeTerm A (weight (generators X.sub))
def Stage.map (X : Stage A m) : Map X.term.toRepresentation X.N :=
  cover (generators X.sub)

def Stage.next (X : Stage A m) : Stage A m :=
  ⟨X.term.toRepresentation, kernel X.map, bounded_free (generators X.sub) X.low⟩

def stages (hb : bounded M m) : ℕ → Stage A m
  | 0 => ⟨M, ⟨⊤, fun _ _ _ => trivial, fun _ _ _ => trivial⟩, hb⟩
  | n+1 => (stages hb n).next

theorem Stage.range (X : Stage A m) : LinearMap.range X.map.f = X.sub.K :=
  cover_range (generators X.sub) X.low

theorem Stage.minimal (X : Stage A m) (v : V X.next.term.toRepresentation)
    (g : X.term.G) : X.next.map.f v (X.term.idx (oneOp p,g)) = 0 := by
  have h : X.next.map.f v ∈ LinearMap.ker X.map.f := by
    change X.next.map.f v ∈ X.next.sub.K
    rw [← X.next.range]
    exact ⟨v,rfl⟩
  exact relation (generators X.sub) (Fact.out : p.Prime) (LinearMap.mem_ker.mp h) g

def resolution (hb : bounded M m) : Minimal M where
  P s := (stages hb s).term
  aug := (stages hb 0).map
  d s := (stages hb (s+1)).map
  onto := LinearMap.range_eq_top.mp (stages hb 0).range
  exact₀ := (stages hb 1).range
  exact_s s := (stages hb (s+2)).range
  minimal s := (stages hb s).minimal

end Resolution

theorem resolutions : Resolutions := by
  intro p hp A M h
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm⟩ := (Set.finite_range M.deg).bddBelow
  exact ⟨Resolution.resolution (M := M) (m := m) fun i => hm (Set.mem_range_self i)⟩

namespace Restriction
open Resolution Submodule
open scoped Classical
variable (A : Steenrod p) (B : Set (Op p))

/-- The decomposables for restriction of the left regular representation. -/
def decomposables := span (ZMod p) {x : Alg p | ∃ b ∈ B, ∃ i : Op p,
    0 < b.1 ∧ A.mul (basis p b) (basis p i) = x}

def residue (i : Op p) := (decomposables A B).mkQ (basis p i)

/-- A consequence of the Cartan diagonal. Contract the left factor
against the monomial dual to b, then reduce the right factor modulo B⁺A. -/
def Contractions : Prop :=
  ∀ b ∈ B, ∃ L : Alg p →ₗ[ZMod p] (Alg p ⧸ decomposables A B),
    ∀ c ∈ B, b.1 ≤ c.1 → ∀ i,
      L (A.mul (basis p c) (basis p i)) = if b = c then residue A B i else 0

variable {A B} {J : Type} (u : J → Op p)

def multiply (A : Steenrod p) (B : Set (Op p)) :
    Vec p (B × J) →ₗ[ZMod p] Alg p :=
  lin fun z => A.mul (basis p z.1.val) (basis p (u z.2))

theorem basis_span {I : Type} {T : Submodule (ZMod p) (Vec p I)}
    (x : Vec p I) (h : ∀ i, x i ≠ 0 → basis p i ∈ T) : x ∈ T := by
  rw [← Finsupp.sum_single x]
  apply Submodule.sum_mem
  intro i hi
  have e : Finsupp.single i (x i) = x i • basis p i := by simp [basis]
  rw [e]
  exact T.smul_mem _ (h i (Finsupp.mem_support_iff.mp hi))

theorem stable_range (hb : FiniteHopf A B) (b : Op p) (h : b ∈ B)
    {x : Alg p} (hx : x ∈ LinearMap.range (multiply u A B)) :
    A.mul (basis p b) x ∈ LinearMap.range (multiply u A B) := by
  unfold multiply lin at *
  rw [Finsupp.range_linearCombination] at hx ⊢
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem y hy =>
    obtain ⟨⟨c,j⟩,rfl⟩ := hy
    rw [← A.assoc]
    apply (show A.mul (basis p b) (basis p c.val) ∈
      (span (ZMod p) (Set.range fun z : B × J =>
        A.mul (basis p z.1.val) (basis p (u z.2)))).comap (A.mul.flip (basis p (u j))) from ?_)
    apply basis_span
    intro i hi
    exact subset_span ⟨(⟨i,hb.2.2.1 b h c.val c.property i hi⟩,j),rfl⟩

theorem onto (hb : FiniteHopf A B)
    (hs : span (ZMod p) (Set.range (residue A B ∘ u)) =
      span (ZMod p) (Set.range (residue A B))) :
    Function.Surjective (multiply u A B) := by
  let T := LinearMap.range (multiply u A B)
  have hu (j : J) : basis p (u j) ∈ T := by
    refine ⟨basis p (⟨oneOp p,hb.2.1⟩,j), ?_⟩
    unfold multiply
    rw [lin_basis]
    exact (A.unit _).1
  have aux : ∀ n : ℕ, ∀ i : Op p, i.1 < n → basis p i ∈ T := by
    intro n
    induction n with
    | zero => intro i hi; omega
    | succ n ih =>
      intro i hi
      let P := part (regular A) (i.1:ℤ)
      have hspan : span (ZMod p) (Set.range (residue A B ∘ u)) ≤
          (T.comap P).map (decomposables A B).mkQ := by
        apply span_le.mpr
        rintro _ ⟨j,rfl⟩
        refine ⟨basis p (u j), ?_, rfl⟩
        change P (basis p (u j)) ∈ T
        unfold P part
        erw [lin_basis]
        split
        · exact hu j
        · exact T.zero_mem
      rw [hs] at hspan
      obtain ⟨x,hx,he⟩ := hspan (subset_span (Set.mem_range_self i))
      have hd : basis p i - x ∈ decomposables A B := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change (decomposables A B).mkQ _ = 0
        rw [map_sub,he]
        exact sub_self _
      have hle : decomposables A B ≤ T.comap P := by
        apply span_le.mpr
        rintro _ ⟨b,hb',l,hl,rfl⟩
        change part (regular A) _ (A.mul _ _) ∈ T
        have hhom : hom (regular A) ((b.1:ℤ)+l.1) (A.mul (basis p b) (basis p l)) :=
          (regular A).graded b l
        rw [part_of_hom hhom]
        split
        · exact stable_range u hb b hb' (ih l (by omega))
        · exact T.zero_mem
      have ht : P (basis p i) ∈ T := by
        have hh := (T.comap P).add_mem (hle hd) hx
        rwa [sub_add_cancel] at hh
      unfold P part at ht
      erw [lin_basis, ite_eq_left rfl] at ht
      exact ht
  intro x
  exact basis_span (T := T) x fun i _ => aux (i.1+1) i (by omega)

def row (b : B) (J : Type) : Vec p (B × J) →ₗ[ZMod p] Vec p J :=
  lin fun z => if b = z.1 then basis p z.2 else 0

theorem row_apply (b : B) (j : J) (v : Vec p (B × J)) :
    row b J v j = v (b,j) := by
  apply on_basis (f := (Finsupp.lapply j).comp (row b J)) (g := Finsupp.lapply (b,j)) _ v
  rintro ⟨c,k⟩
  simp only [LinearMap.comp_apply, row, lin_basis]
  by_cases e : b = c
  · subst c; simp [basis,Finsupp.single_apply]
  · simp [basis,e]

theorem injective (hc : Contractions A B)
    (hli : LinearIndependent (ZMod p) (residue A B ∘ u)) :
    Function.Injective (multiply u A B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra h
  obtain ⟨⟨b,j⟩,hj,hmin⟩ := Finset.exists_min_image v.support
    (fun z => z.1.val.1) (Finsupp.support_nonempty_iff.mpr h)
  obtain ⟨L,hL⟩ := hc _ b.property
  let F := lin (p := p) (residue A B ∘ u)
  have he : (L.comp (multiply u A B) - F.comp (row b J)) v = 0 := by
    apply eval_zero
    rintro ⟨c,k⟩ hk
    have hbc : b.val.1 ≤ c.val.1 := hmin (c,k) (Finsupp.mem_support_iff.mpr hk)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, multiply, row, lin_basis]
    rw [hL _ c.property hbc]
    by_cases e : b = c
    · subst c; simp [F]
    · have ne : b.val ≠ c.val := fun he => e (Subtype.ext he)
      simp [e,ne]
  rw [LinearMap.sub_apply, LinearMap.comp_apply, hv, map_zero, sub_eq_zero,
    LinearMap.comp_apply] at he
  have hz : row b J v = 0 := hli (he.symm.trans (map_zero F).symm)
  apply Finsupp.mem_support_iff.mp hj
  rw [← row_apply,hz]
  rfl

theorem free [Fact p.Prime] (hb : FiniteHopf A B) (hc : Contractions A B) :
    FreeOver A B := by
  obtain ⟨J,u,_,hs,hli⟩ := exists_linearIndependent' (ZMod p) (residue A B)
  refine ⟨J, fun j => basis p (u j), fun j => (u j).1,
    LinearEquiv.ofBijective (multiply u A B) ⟨injective u hc hli,onto u hb hs⟩, ?_, ?_⟩
  · intro j i hi
    by_cases he : i = u j
    · rw [he]
    · simp [basis,he] at hi
  · intro b j
    change multiply u A B (basis p (b,j)) = _
    unfold multiply
    rw [lin_basis]


def slice (B : Set (Op p)) (A : Steenrod p) (b : Op p) :
    Square p →ₗ[ZMod p] (Alg p ⧸ decomposables A B) :=
  lin fun z => if b = z.1 then residue A B z.2 else 0

theorem slice_tensor (b : Op p) (x y : Alg p) :
    slice B A b (tensor x y) = x b • (decomposables A B).mkQ y := by
  let F := lin (p := p) fun i : Op p => lin (p := p) (fun j => basis p (i,j)) y
  apply on_basis (f := (slice B A b).comp F)
    (g := (Finsupp.lapply b).smulRight ((decomposables A B).mkQ y)) _ x
  intro i
  simp only [LinearMap.comp_apply, F, lin_basis, LinearMap.smulRight_apply, Finsupp.lapply_apply]
  apply on_basis (f := (slice B A b).comp (lin (p := p) fun j => basis p (i,j)))
    (g := (basis p i b) • (decomposables A B).mkQ) _ y
  intro j
  simp only [LinearMap.comp_apply, lin_basis, slice, LinearMap.smul_apply]
  by_cases e : b = i
  · subst i; simp [residue,basis]
  · simp [basis,e]

theorem slice_cross_pos (b : Op p) (r s : Op p × Op p)
    (hr : r.2 ∈ B) (hp : 0 < r.2.1) :
    slice B A b (cross A r s) = 0 := by
  unfold cross
  rw [map_smul,slice_tensor,Submodule.mkQ_apply]
  have h : A.mul (basis p r.2) (basis p s.2) ∈ decomposables A B :=
    subset_span ⟨r.2,hr,s.2,hp,rfl⟩
  rw [(Submodule.Quotient.mk_eq_zero _).mpr h,smul_zero,smul_zero]

theorem slice_main (b c i : Op p) (hbc : b.1 ≤ c.1) (D : Diagonal A) :
    slice B A b (lin (p := p) (cross A (c,oneOp p)) (D.delta (basis p i))) =
      if b = c then residue A B i else 0 := by
  let F := (slice B A b).comp (lin (p := p) (cross A (c,oneOp p)))
  have he : F (D.delta (basis p i) - basis p (oneOp p,i)) = 0 := by
    apply eval_zero
    intro s hs
    have pos := D.counitLeft i s hs
    have h : A.mul (basis p c) (basis p s.1) b = 0 := by
      by_contra hn
      have := A.graded c s.1 b hn
      omega
    simp only [F,LinearMap.comp_apply,lin_basis,cross,map_smul,slice_tensor,h,zero_smul,smul_zero]
  rw [map_sub,sub_eq_zero] at he
  change F _ = _
  rw [he]
  simp only [F,LinearMap.comp_apply,lin_basis,cross,map_smul,slice_tensor,
    (A.unit _).1,(A.unit _).2]
  by_cases e : b = c
  · subst c; simp [basis,residue,oneOp]
  · simp [basis,e]

theorem contractions (hb : FiniteHopf A B) (D : Diagonal A) :
    Contractions A B := by
  intro b _
  refine ⟨(slice B A b).comp D.delta, ?_⟩
  intro c hc hbc i
  let F := (slice B A b).comp
    (lin (p := p) fun r => lin (p := p) (cross A r) (D.delta (basis p i)))
  have he : F (D.delta (basis p c) - basis p (c,oneOp p)) = 0 := by
    apply eval_zero
    intro r hr
    obtain ⟨hpos,hx,hy⟩ := D.counitRight c r hr
    simp only [F,LinearMap.comp_apply,lin_basis]
    apply eval_zero ((slice B A b).comp (lin (p := p) (cross A r))) _
    intro s _
    rw [LinearMap.comp_apply,lin_basis]
    exact slice_cross_pos _ _ _ (hb.2.2.2 c hc r.2 hx hy) hpos
  rw [map_sub,sub_eq_zero] at he
  rw [LinearMap.comp_apply,D.product]
  change F _ = _
  rw [he]
  simp only [F,LinearMap.comp_apply,lin_basis]
  exact slice_main b c i hbc D

end Restriction
 
open Restriction

theorem freeness (cartan : CartanDiagonal) : Freeness := by
  intro p hp A B hb
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨D⟩ := cartan p hp A
  exact Restriction.free hb (contractions hb D)

namespace Cartan
open UniversalHomologySpec MilnorConvolutionSpec MilnorConvolution
open Finset.HasAntidiagonal
open scoped Classical
set_option maxHeartbeats 900000

theorem twist_mul (f g : Fn p) : twist (C p f g) = C p (twist f) (twist g) := by
  funext w
  change (-1:ZMod p)^weight p w * splitLin p w (fun a b => f a * g b) =
    splitLin p w (fun a b => twist f a * twist g b)
  rw [← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub]
  apply homogeneous
  intro a b h
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,twist,← h,pow_add]
  ring

theorem triple (n : ℕ) (F : ℕ → ℕ → ℕ → ZMod p) :
    ∑ t ∈ antidiagonal n, ∑ r ∈ antidiagonal t.1, F r.1 r.2 t.2 =
    ∑ t ∈ antidiagonal n, ∑ r ∈ antidiagonal t.2, F t.1 r.1 r.2 := by
  rw [Finset.sum_sigma',Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨(x.2.1,x.2.2+x.1.2),x.2.2,x.1.2⟩)
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [Finset.mem_sigma,mem_antidiagonal] at *
    exact ⟨by omega,trivial⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ h ⟨⟨e,f⟩,g,i⟩ h' he
    simp only [Finset.mem_sigma,mem_antidiagonal,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at *
    omega
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    refine ⟨⟨(a+c,d),a,c⟩, ?_, ?_⟩ <;>
      simp only [Finset.mem_sigma,mem_antidiagonal,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at * <;> simp only [true_and,and_true] <;> omega
  · intros; rfl

theorem dc (i : ℕ) (f g : Fn p) : D i (C p f g) =
    ∑ t ∈ antidiagonal i, C p (D t.1 f) (D t.2 g) := DC i f g

theorem bc (f g : Fn p) : MilnorConvolution.B (C p f g) =
    if p = 2 then 0 else C p (MilnorConvolution.B f) g +
      C p (twist f) (MilnorConvolution.B g) := BC f g

theorem assoc (f g h : Fn p) : C p (C p f g) h = C p f (C p g h) := by
  funext w
  induction w generalizing f g h with
  | nil => exact mul_assoc (f []) (g []) (h [])
  | cons i w ih =>
    cases i with
    | zero =>
      change MilnorConvolution.B (C p (C p f g) h) w =
        MilnorConvolution.B (C p f (C p g h)) w
      by_cases hp : p = 2
      · simp only [bc,hp,ite_true]
      simp only [bc,ite_eq_right hp,twist_mul,map_add,LinearMap.add_apply,Pi.add_apply,ih,add_assoc]
    | succ n =>
      change D (n+1) (C p (C p f g) h) w = D (n+1) (C p f (C p g h)) w
      simp only [dc,map_sum,LinearMap.sum_apply,Finset.sum_apply,ih]
      exact triple (n+1) (fun a b c => C p (D a f) (C p (D b g) (D c h)) w)

theorem flip_split (w : Word) (H : Word → Word → ZMod p) :
    splitSum p w H =
    splitSum p w (fun a b => (-1)^(weight p a * weight p b) * H b a) := by
  induction w generalizing H with
  | nil => simp [splitSum,weight]
  | cons i w ih =>
    cases i with
    | zero =>
      rw [splitSum,splitSum]
      split
      · rfl
      next hp =>
        rw [add_comm, ih (fun a b => (-1)^weight p a * H a (0::b)),
          ih (fun a b => H (0::a) b)]
        congr 1
        · apply congrArg (splitSum p w)
          funext a b
          simp only [weight,shift,ite_eq_right hp,ite_true,add_mul,one_mul,pow_add]
          ring
        · apply congrArg (splitSum p w)
          funext a b
          simp only [weight,shift,ite_eq_right hp,ite_true,mul_add,mul_one,pow_add]
          rw [← mul_assoc,← pow_add,← pow_add, show weight p a + (weight p a + weight p a * weight p b) =
            2*weight p a + weight p a * weight p b by omega,pow_add,pow_mul]
          simp
    | succ n =>
      rw [splitSum,splitSum,← Finset.Nat.sum_antidiagonal_swap]
      apply Finset.sum_congr rfl
      intro t _
      rw [ih]
      apply congrArg (splitSum p w)
      funext a b
      simp only [wt,Prod.fst_swap,Prod.snd_swap]
      by_cases hp : p = 2
      · subst p; simp [show (-1 : ZMod 2) = 1 by decide]
      simp only [ite_eq_right hp]
      rw [show (2*t.1*(p-1)+weight p a)*(2*t.2*(p-1)+weight p b) =
        2*(t.1*(p-1)*(2*t.2*(p-1)+weight p b) + weight p a*t.2*(p-1)) +
          weight p a * weight p b by ring, pow_add, pow_mul]
      simp

theorem swap_delta (u v : Word) :
    C p (delta p u) (delta p v) =
      ((-1:ZMod p)^(weight p v * weight p u)) • C p (delta p v) (delta p u) := by
  funext w
  change splitSum p w (fun a b => delta p u a * delta p v b) =
    ((-1:ZMod p)^(weight p v * weight p u)) • splitLin p w (fun a b => delta p v a * delta p u b)
  rw [flip_split,← map_smul]
  apply congrArg (splitSum p w)
  funext a b
  by_cases ha : a = v <;> by_cases hb : b = u <;> simp [ha,hb,delta]

open MilnorSpec (tower)
theorem tower_sign (hp : p.Prime) (i : ℕ) :
    (-1:ZMod p)^weight p (tower p i) = 1 := by
  have e := congrFun (fixed (cleanDelta (noZero hp i) : Clean (X p i))) (tower p i)
  simpa [twist,X,delta] using e

theorem swap_X (hp : p.Prime) (i : ℕ) (v : Word) :
    C p (X p i) (delta p v) = C p (delta p v) (X p i) := by
  rw [X,swap_delta,mul_comm (weight p v),pow_mul,tower_sign hp,one_pow,one_smul]

theorem tau_sign (hp : p.Prime) (h : p ≠ 2) (i : ℕ) :
    (-1:ZMod p)^weight p (tower p i ++ [0]) = -1 := by
  have e (l : Word) : weight p (l ++ [0]) = weight p l + 1 := by
    induction l <;> simp_all [weight,shift,add_assoc]
  rw [e,pow_succ,tower_sign hp,one_mul]

theorem swap_T (hp : p.Prime) (h : p ≠ 2) (i j : ℕ) :
    C p (T p i) (T p j) = (-1:ZMod p) • C p (T p j) (T p i) := by
  unfold T
  rw [swap_delta,pow_mul,tau_sign hp h,tau_sign hp h]

theorem sq_T [Fact p.Prime] (h : p ≠ 2) (i : ℕ) :
    C p (T p i) (T p i) = 0 := by
  have hp : p.Prime := Fact.out
  have he := swap_T hp h i i
  have hn : (2:ZMod p) ≠ 0 := by
    have hlt : 2 < p := by have := hp.two_le; omega
    apply ne_of_apply_ne ZMod.val
    rw [ZMod.val_zero,show (2:ZMod p) = ↑(2:ℕ) by simp,ZMod.val_natCast_of_lt hlt]
    decide
  funext w
  have e := congrFun he w
  simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul] at e
  exact (mul_eq_zero.mp (show (2:ZMod p)* C p (T p i) (T p i) w = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e)).resolve_left hn

theorem cons_prod (f : ℕ → Fn p) (i : ℕ) (l : List ℕ) :
    prod p f (i::l) = C p (f i) (prod p f l) := rfl

theorem good_prod (f : ℕ → Fn p) (l : List ℕ) (h : p = 2 → ∀ i ∈ l, Clean (f i)) :
    p = 2 → Clean (prod p f l) := by
  intro hp
  induction l with
  | nil => exact cleanDelta (by simp)
  | cons i l ih => exact cleanC (h hp i (by simp)) (ih fun e j hj => h e j (by simp [hj]))

theorem left_unit (x : Fn p) (h : p = 2 → Clean x) : C p (U p) x = x :=
  funext fun w => (unitC x h w).1
theorem right_unit (x : Fn p) (h : p = 2 → Clean x) : C p x (U p) = x :=
  funext fun w => (unitC x h w).2

theorem cat_prod (f : ℕ → Fn p) (l r : List ℕ) (h : p = 2 → ∀ i ∈ r, Clean (f i)) :
    C p (prod p f l) (prod p f r) = prod p f (l ++ r) := by
  induction l with
  | nil => exact left_unit _ (good_prod _ r h)
  | cons i l ih => rw [cons_prod,assoc,ih,List.cons_append,cons_prod]

theorem perm_prod (f : ℕ → Fn p) (comm : ∀ i j, ∃ c : ZMod p, C p (f i) (f j) =
    c • C p (f j) (f i)) {l r : List ℕ} (e : l.Perm r) :
    ∃ c : ZMod p, prod p f l = c • prod p f r := by
  induction e with
  | nil => exact ⟨1,by simp⟩
  | cons i _ ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨c, by rw [cons_prod,cons_prod,h,map_smul]⟩
  | swap i j l =>
    obtain ⟨c,h⟩ := comm j i
    refine ⟨c, ?_⟩
    simp only [cons_prod,← assoc]
    rw [h,map_smul,LinearMap.smul_apply]
  | trans _ _ ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a*b, by rw [ha,hb,mul_smul]⟩

theorem tau_repeat [Fact p.Prime] (hp : p ≠ 2) (i : ℕ) (l : List ℕ) (hi : i ∈ l) :
    C p (T p i) (prod p (T p) l) = 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [cons_prod,← assoc]
    rcases List.mem_cons.mp hi with rfl|h
    · rw [sq_T hp,map_zero]; rfl
    · rw [swap_T Fact.out hp,map_smul,LinearMap.smul_apply,assoc,ih h,map_zero,smul_zero]

theorem tau_nodup [Fact p.Prime] (hp : p ≠ 2) (l : List ℕ) (h : prod p (T p) l ≠ 0) :
    l.Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons]
    exact ⟨fun hi => h (tau_repeat hp i l hi), ih fun he => h (by rw [cons_prod,he,map_zero])⟩

def sorted (l : List ℕ) := l.mergeSort (fun a b => decide (a ≤ b))

theorem sorted_le (l : List ℕ) : (sorted l).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' (· ≤ ·) l

theorem sorted_perm (l : List ℕ) : l.Perm (sorted l) := (List.mergeSort_perm _ _).symm

theorem sorted_sub {l r : List ℕ} (h : l.Pairwise (· ≤ ·)) (e : l.Sublist r) :
    l.Sublist (sorted r) := by
  unfold sorted
  apply List.sublist_mergeSort _ _ _ e
  · intros; simp_all; omega
  · intros; simp; omega
  · simpa using h

theorem prod_comm (f g : ℕ → Fn p) (x y : List ℕ)
    (hf : p = 2 → ∀ i ∈ x, Clean (f i)) (hg : p = 2 → ∀ i ∈ y, Clean (g i))
    (h : ∀ i j, C p (f i) (g j) = C p (g j) (f i)) :
    C p (prod p f x) (prod p g y) = C p (prod p g y) (prod p f x) := by
  induction x with
  | nil => exact (left_unit _ (good_prod _ y hg)).trans (right_unit _ (good_prod _ y hg)).symm
  | cons i x ih =>
    have aux : C p (f i) (prod p g y) = C p (prod p g y) (f i) := by
      clear ih
      induction y with
      | nil =>
        have hi := fun hp => hf hp i (by simp)
        exact (right_unit _ hi).trans (left_unit _ hi).symm
      | cons j y ih' =>
        rw [cons_prod,← assoc,h,assoc,ih' (fun hp k hk => hg hp k (by simp [hk])),assoc]
    rw [cons_prod,assoc,ih (fun hp k hk => hf hp k (by simp [hk])),← assoc,aux,assoc]

theorem factor [Fact p.Prime] (i j : Op p) (hne : C p (ev i) (ev j) ≠ 0) :
    ∃ k : Op p, divides i k ∧ divides j k ∧ ∃ a : ZMod p, C p (ev i) (ev j) = a • ev k := by
  have hp : p.Prime := Fact.out
  obtain ⟨di,⟨x,y⟩,hx,sx,sy,hy,dx⟩ := i
  obtain ⟨dj,⟨z,w⟩,hz,sz,sw,hw,dz⟩ := j
  let P := prod p (X p)
  let Q := prod p (T p)
  have clean (l : List ℕ) : p = 2 → ∀ k ∈ l, Clean (X p k) :=
    fun _ k _ => cleanDelta (noZero hp k)
  have hc (l : List ℕ) (e : p = 2 → l = []) : p = 2 → ∀ k ∈ l, Clean (T p k) := by
    intro h; simp [e h]
  have eq : C p (C p (P x) (Q y)) (C p (P z) (Q w)) = C p (P (x++z)) (Q (y++w)) := by
    have comm : C p (P z) (Q y) = C p (Q y) (P z) :=
      prod_comm _ _ _ _ (clean z) (hc y hy) fun i j => swap_X hp i _
    rw [assoc,← assoc (Q y),← comm,assoc (P z),← assoc]
    unfold P Q
    rw [cat_prod _ _ _ (clean z),cat_prod _ _ _ (hc w hw)]
  have ep : ∃ c : ZMod p, P (x++z) = c • P (sorted (x++z)) :=
    perm_prod _ (fun i j => ⟨1, by rw [one_smul]; exact swap_X hp i _⟩) (sorted_perm _)
  have ey : p = 2 → y++w = [] := fun h => List.append_eq_nil_iff.mpr ⟨hy h,hw h⟩
  have sn : sorted [] = [] := (sorted_perm []).symm.eq_nil
  have eq' : ∃ c : ZMod p, Q (y++w) = c • Q (sorted (y++w)) := by
    by_cases h : p = 2
    · exact ⟨1,by rw [ey h,one_smul,sn]⟩
    exact perm_prod _ (fun i j => ⟨-1, swap_T hp h i j⟩) (sorted_perm _)
  obtain ⟨a,ha⟩ := ep
  obtain ⟨b,hb⟩ := eq'
  change C p (C p (P x) (Q y)) (C p (P z) (Q w)) ≠ 0 at hne
  have nd : (sorted (y++w)).Nodup := by
    by_cases h : p = 2
    · rw [ey h,sn]; exact List.nodup_nil
    apply tau_nodup h
    intro he
    change Q (sorted (y++w)) = 0 at he
    apply hne
    rw [eq,hb,he,smul_zero,map_zero]
  have lt : (sorted (y++w)).Pairwise (· < ·) :=
    ((sorted_le _).and nd).imp fun e => lt_of_le_of_ne e.1 e.2
  have pos : ∀ k ∈ sorted (x++z), 0 < k := by
    intro k hk
    rcases List.mem_append.mp ((sorted_perm _).mem_iff.mpr hk) with h|h
    · exact hx k h
    · exact hz k h
  refine ⟨⟨_, (sorted (x++z),sorted (y++w)),pos,sorted_le _,lt,fun h => by rw [ey h,sn],rfl⟩,
    ⟨sorted_sub sx (List.sublist_append_left _ _),
      sorted_sub (sy.imp le_of_lt) (List.sublist_append_left _ _)⟩,
    ⟨sorted_sub sz (List.sublist_append_right _ _),
      sorted_sub (sw.imp le_of_lt) (List.sublist_append_right _ _)⟩, a*b,?_⟩
  change C p (C p (P x) (Q y)) (C p (P z) (Q w)) = (a*b) • C p (P _) (Q _)
  rw [eq,ha,hb,map_smul (C p),LinearMap.smul_apply,map_smul,mul_smul]

abbrev valid (p : ℕ) (w : Word) := p = 2 → 0 ∉ w
theorem supported_prod (hp : p.Prime) (f : ℕ → Fn p) (d : ℕ → ℕ) (l : List ℕ)
    (h : ∀ i ∈ l, Supported p (d i) (f i)) :
    Supported p (l.map d).sum (prod p f l) := by
  induction l with
  | nil =>
    intro w hw
    have e : w = [] := by by_contra he; simp [prod,delta,he] at hw
    simp [e,weight]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    exact (closure p hp _ _ _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))).1

theorem supported_ev (hp : p.Prime) (i : Op p) : Supported p i.1 (ev i) := by
  rcases i with ⟨d,⟨x,y⟩,_,_,_,hy,rfl⟩
  apply (closure p hp _ _ _ _ (supported_prod hp (X p) (MilnorSpec.xiDeg p) x ?_)
    (supported_prod hp (T p) (MilnorSpec.tauDeg p) y ?_)).1
  · intro i _ w hw
    have e : w = tower p i := by by_contra h; simp [X,delta,h] at hw
    subst w
    exact ⟨Milnor.tower_weight hp _,fun _ => noZero hp _⟩
  · intro i hi w hw
    have h : p ≠ 2 := fun e => by have : y = [] := hy e; simp [this] at hi
    have e : w = tower p i ++ [0] := by by_contra hn; simp [T,delta,hn] at hw
    subst w
    exact ⟨(Milnor.tauWord hp h i).property.2,fun e => (h e).elim⟩

open Resolution (lin lin_basis on_basis)
variable [Fact p.Prime]

theorem coord_exists (A : Steenrod p) (i j : Op p) :
    ∃ f : Alg p →ₗ[ZMod p] ZMod p,
      (∀ w, valid p w → f (A.word w) = C p (ev i) (ev j) w) ∧
      ∀ k, f (basis p k) ≠ 0 → divides i k ∧ divides j k := by
  by_cases h : C p (ev i) (ev j) = 0
  · exact ⟨0,fun w _ => by simp [h],fun k hn => (hn rfl).elim⟩
  obtain ⟨k,hi,hj,a,e⟩ := factor i j h
  refine ⟨a • Finsupp.lapply k, ?_, ?_⟩
  · intro w hw
    simp only [LinearMap.smul_apply,Finsupp.lapply_apply,A.pairing w hw,e,Pi.smul_apply,ev]
  · intro l hl
    by_cases he : k = l
    · subst l; exact ⟨hi,hj⟩
    · simp [basis,he] at hl

def coord (A : Steenrod p) (r : Op p × Op p) := (coord_exists A r.1 r.2).choose

def splitVec (p : ℕ) : Word → (Word → Word → Square p) → Square p
  | [], H => H [] []
  | 0::w,H => if p = 2 then 0 else
      splitVec p w (fun a b => H (0::a) b) +
      splitVec p w (fun a b => ((-1:ZMod p)^weight p a) • H a (0::b))
  | (i+1)::w,H => ∑ t ∈ antidiagonal (i+1),
      splitVec p w (fun a b => H (takePower t.1 a) (takePower t.2 b))

theorem eval_split (L : Square p →ₗ[ZMod p] ZMod p) (w : Word) (H : Word → Word → Square p) :
    L (splitVec p w H) = splitSum p w (fun a b => L (H a b)) := by
  induction w generalizing H with
  | nil => rfl
  | cons i w ih =>
    cases i with
    | zero => by_cases h : p = 2 <;> simp [splitVec,splitSum,h,ih]
    | succ n => simp [splitVec,splitSum,ih]

set_option linter.unusedSectionVars false
theorem split_congr (w : Word) (hw : valid p w) (F G : Word → Word → ZMod p)
    (he : ∀ a b, valid p a → valid p b → F a b = G a b) :
    splitSum p w F = splitSum p w G := by
  induction w generalizing F G with
  | nil => exact he _ _ (by simp [valid]) (by simp [valid])
  | cons i w ih =>
    have hv : valid p w := fun e h => hw e (List.mem_cons_of_mem _ h)
    cases i with
    | zero =>
      have h : p ≠ 2 := fun e => hw e (by simp)
      exact congrArg _ (show F = G from funext fun a => funext fun b =>
        he a b (fun e => (h e).elim) (fun e => (h e).elim))
    | succ n =>
      rw [splitSum,splitSum]
      apply Finset.sum_congr rfl
      intro t _
      have ht (i : ℕ) (v : Word) (hv : valid p v) : valid p (takePower i v) := by
        intro e; cases i <;> simp [takePower,hv e]
      exact ih hv _ _ fun a b ha hb => he _ _ (ht _ a ha) (ht _ b hb)

theorem tensor_apply (x y : Alg p) (i j : Op p) :
    tensor x y (i,j) = x i * y j := by
  let F := lin (p := p) fun a : Op p => lin (p := p) (fun b => basis p (a,b)) y
  apply on_basis (f := (Finsupp.lapply (i,j)).comp F)
    (g := (Finsupp.lapply i).smulRight (y j)) _ x
  intro a
  simp only [LinearMap.comp_apply,F,lin_basis,LinearMap.smulRight_apply,Finsupp.lapply_apply]
  apply on_basis (f := (Finsupp.lapply (i,j)).comp (lin (p := p) (fun b => basis p (a,b))))
    (g := (basis p a i) • (Finsupp.lapply j : Alg p →ₗ[ZMod p] ZMod p)) _ y
  intro b
  simp only [LinearMap.comp_apply,lin_basis,LinearMap.smul_apply,Finsupp.lapply_apply]
  by_cases h : i = a
  · subst i; simp [basis,Finsupp.single_apply]
  · simp [basis,h]

def W (A : Steenrod p) (w : Word) := splitVec p w fun a b => tensor (A.word a) (A.word b)

theorem word_coord (A : Steenrod p) (w : Word) (hw : valid p w) (r : Op p × Op p) :
    W A w r = coord A r (A.word w) := by
  rw [coord,(coord_exists A r.1 r.2).choose_spec.1 w hw]
  change (Finsupp.lapply r : Square p →ₗ[ZMod p] ZMod p) (W A w) = _
  unfold W
  rw [eval_split]
  apply split_congr w hw
  intro a b ha hb
  rw [Finsupp.lapply_apply,tensor_apply,A.pairing _ ha,A.pairing _ hb]

theorem total_coord (A : Steenrod p) (x : Alg p) :
    ∃ z : Square p, ∀ r, z r = coord A r x := by
  have hx : x ∈ Submodule.span (ZMod p) (A.word '' {w | p = 2 → 0 ∉ w}) := by
    rw [A.spans]; trivial
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨w,hw,rfl⟩ := h
    exact ⟨_, word_coord A w hw⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    exact ⟨u+v,by simp [hu,hv]⟩
  | smul c x _ hx =>
    obtain ⟨u,hu⟩ := hx
    exact ⟨c • u,by simp [hu]⟩

def diag (A : Steenrod p) : Alg p →ₗ[ZMod p] Square p where
  toFun x := (total_coord A x).choose
  map_add' x y := by
    apply Finsupp.ext; intro r
    rw [Finsupp.add_apply,(total_coord A (x+y)).choose_spec,(total_coord A x).choose_spec,
      (total_coord A y).choose_spec,map_add]
  map_smul' c x := by
    apply Finsupp.ext; intro r
    rw [Finsupp.smul_apply,(total_coord A (c • x)).choose_spec,(total_coord A x).choose_spec,map_smul]; rfl

theorem diag_word (A : Steenrod p) (w : Word) (hw : valid p w) : diag A (A.word w) = W A w := by
  ext r
  exact ((total_coord A _).choose_spec r).trans (word_coord A w hw r).symm

theorem by_words {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y] (A : Steenrod p)
    (f g : Alg p →ₗ[ZMod p] Y) (h : ∀ w, valid p w → f (A.word w) = g (A.word w))
    (x : Alg p) : f x = g x := by
  have hx : x ∈ Submodule.span (ZMod p) (A.word '' {w | p = 2 → 0 ∉ w}) := by
    rw [A.spans]; trivial
  induction hx using Submodule.span_induction with
  | mem x e => obtain ⟨w,hw,rfl⟩ := e; exact h _ hw
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,map_smul,hx]

theorem one_ev : ev (oneOp p) = U p := left_unit _ (fun _ => cleanDelta (by simp))

theorem ev_clean (i : Op p) : p = 2 → Clean (ev i) :=
  fun e w hw => by by_contra h; exact (supported_ev Fact.out i w h).2 e hw

theorem counit (A : Steenrod p) (i : Op p) (x : Alg p) :
    diag A x (i,oneOp p) = x i ∧ diag A x (oneOp p,i) = x i := by
  have aux (a b : Op p) (h : C p (ev a) (ev b) = ev i) : diag A x (a,b) = x i := by
    apply by_words A ((Finsupp.lapply (a,b)).comp (diag A)) (Finsupp.lapply i) _ x
    intro w hw
    exact ((total_coord A _).choose_spec (a,b)).trans
      (((coord_exists A a b).choose_spec.1 w hw).trans (by rw [h,Finsupp.lapply_apply,A.pairing _ hw]))
  exact ⟨aux _ _ (by rw [one_ev,right_unit _ (ev_clean i)]),
    aux _ _ (by rw [one_ev,left_unit _ (ev_clean i)])⟩

theorem weight_cat (p : ℕ) (x y : Word) : weight p (x++y) = weight p x + weight p y := by
  induction x <;> simp_all [weight,add_assoc]

theorem split_cat (u v : Word) (H : Word → Word → ZMod p) :
    splitSum p (u++v) H =
    splitSum p u (fun a b => splitSum p v fun c d =>
      (-1)^(weight p b*weight p c) * H (a++c) (b++d)) := by
  induction u generalizing H with
  | nil => simp [splitSum,weight]
  | cons i u ih =>
    cases i with
    | zero =>
      rw [List.cons_append,splitSum,splitSum]
      split
      · rfl
      next h =>
        rw [ih,ih]
        congr 1
        apply congrArg (splitSum p u)
        funext a b
        change _ = ((-1:ZMod p)^weight p a) • splitLin p v _
        rw [← map_smul]
        apply congrArg (splitSum p v)
        funext c d
        simp only [weight_cat,Pi.smul_apply,smul_eq_mul,weight,shift,ite_eq_right h,
          ite_true,add_mul,one_mul,pow_add,List.cons_append]
        ring
    | succ n =>
      rw [List.cons_append,splitSum,splitSum]
      apply Finset.sum_congr rfl
      intro t _
      rw [ih]
      apply congrArg (splitSum p u)
      funext a b
      apply congrArg (splitSum p v)
      funext c d
      have e (i : ℕ) (a c : Word) : takePower i a ++ c = takePower i (a++c) := by
        cases i <;> rfl
      rw [e,e]
      by_cases h : p = 2
      · subst p; simp
      rw [wt,ite_eq_right h,add_mul,pow_add,pow_mul _ (2*_ * _),pow_mul,pow_mul]
      simp

def pair (p : ℕ) : Alg p →ₗ[ZMod p] Alg p →ₗ[ZMod p] Square p :=
  lin fun i => lin (p := p) fun j => basis p (i,j)

def box (A : Steenrod p) : Square p →ₗ[ZMod p] Square p →ₗ[ZMod p] Square p :=
  lin fun r => lin (p := p) (cross A r)

theorem lin_app {I J K : Type} [AddCommGroup J] [AddCommGroup K]
    [Module (ZMod p) J] [Module (ZMod p) K] (f : I → J →ₗ[ZMod p] K)
    (x : Vec p I) (y : J) :
    lin (p := p) f x y = lin (p := p) (fun i => f i y) x := by
  apply on_basis (f := (lin (p := p) f).flip y) (g := lin (p := p) fun i => f i y) _ x
  intro i
  simp

theorem pair_tensor (x y : Alg p) : pair p x y = tensor x y := lin_app _ _ _

theorem agree {I J : Type} [AddCommGroup J] [Module (ZMod p) J]
    (f g : Vec p I →ₗ[ZMod p] J) (x : Vec p I)
    (h : ∀ i, x i ≠ 0 → f (basis p i) = g (basis p i)) : f x = g x := by
  rw [← sub_eq_zero]
  apply eval_zero (f-g) x
  intro i hi
  rw [LinearMap.sub_apply,h i hi,sub_self]

theorem cross_words (A : Steenrod p) (a b c d : Word) (ha : valid p a)
    (hb : valid p b) (hc : valid p c) (hd : valid p d) :
    box A (tensor (A.word a) (A.word b)) (tensor (A.word c) (A.word d)) =
      ((-1:ZMod p)^(weight p b * weight p c)) •
        tensor (A.word (a++c)) (A.word (b++d)) := by
  have hac : valid p (a++c) := fun h => by simp [ha h,hc h]
  have hbd : valid p (b++d) := fun h => by simp [hb h,hd h]
  let s : ZMod p := (-1:ZMod p)^(weight p b * weight p c)
  rw [← A.composite _ _ hac,← A.composite _ _ hbd,← pair_tensor,← pair_tensor,← pair_tensor]
  apply on_basis
    (f := ((box A).flip (pair p (A.word c) (A.word d))).comp ((pair p).flip (A.word b)))
    (g := s • (((pair p).flip (A.mul (A.word b) (A.word d))).comp (A.mul.flip (A.word c))))
    _ (A.word a)
  intro i
  apply agree
    (((box A).flip (pair p (A.word c) (A.word d))).comp (pair p (basis p i)))
    (s • ((pair p (A.mul (basis p i) (A.word c))).comp (A.mul.flip (A.word d))))
    (A.word b)
  intro j hj
  apply agree
    ((box A (pair p (basis p i) (basis p j))).comp ((pair p).flip (A.word d)))
    (s • (((pair p).flip (A.mul (basis p j) (A.word d))).comp (A.mul (basis p i))))
    (A.word c)
  intro k hk
  apply on_basis
    (f := (box A (pair p (basis p i) (basis p j))).comp (pair p (basis p k)))
    (g := s • ((pair p (A.mul (basis p i) (basis p k))).comp (A.mul (basis p j))))
    _ (A.word d)
  intro l
  rw [A.pairing _ hb] at hj
  rw [A.pairing _ hc] at hk
  simp only [s,(supported_ev Fact.out j b hj).1,(supported_ev Fact.out k c hk).1,
    LinearMap.comp_apply,LinearMap.smul_apply,pair,box,lin_basis,cross]
  rw [lin_app]; rfl

theorem word_mul (A : Steenrod p) (u v : Word) (hu : valid p u) (hv : valid p v) :
    W A (u++v) = box A (W A u) (W A v) := by
  apply Finsupp.ext
  intro r
  let L : Square p →ₗ[ZMod p] ZMod p := Finsupp.lapply r
  change L (W A (u++v)) = (L.comp ((box A).flip (W A v))) (W A u)
  unfold W
  rw [eval_split,eval_split,split_cat]
  apply split_congr u hu
  intro a b ha hb
  change _ = (L.comp (box A (tensor (A.word a) (A.word b)))) (W A v)
  unfold W
  rw [eval_split]
  apply split_congr v hv
  intro c d hc hd
  rw [LinearMap.comp_apply,cross_words A a b c d ha hb hc hd,map_smul,smul_eq_mul]

theorem diag_mul (A : Steenrod p) (x y : Alg p) :
    diag A (A.mul x y) = box A (diag A x) (diag A y) := by
  apply by_words A ((diag A).comp (A.mul.flip y))
    (((box A).flip (diag A y)).comp (diag A)) _ x
  intro u hu
  apply by_words A ((diag A).comp (A.mul (A.word u)))
    ((box A (diag A (A.word u))).comp (diag A)) _ y
  intro v hv
  have hw : valid p (u++v) := fun h => by simp [hu h,hv h]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,A.composite _ _ hw,diag_word A _ hw,
    diag_word A _ hu,diag_word A _ hv,word_mul A u v hu hv]

def diagonal (A : Steenrod p) : Diagonal A where
  delta := diag A
  counitRight := by
    rintro c ⟨i,j⟩ h
    have hj : j ≠ oneOp p := by
      intro e
      subst j
      rw [Finsupp.sub_apply,(counit A i _).1] at h
      simp [basis,Finsupp.single_apply] at h
    have hn : coord A (i,j) (basis p c) ≠ 0 := by
      rw [← (total_coord A (basis p c)).choose_spec]
      rw [Finsupp.sub_apply,show basis p (c,oneOp p) (i,j) = 0 by simp [basis,hj],
        sub_zero] at h
      exact h
    exact ⟨Nat.pos_of_ne_zero (fun e => hj (op_zero Fact.out _ e)),
      ((coord_exists A i j).choose_spec.2 c hn).2⟩
  counitLeft := by
    rintro c ⟨i,j⟩ h
    apply Nat.pos_of_ne_zero
    intro e
    have hi := op_zero Fact.out i e
    subst i
    rw [Finsupp.sub_apply,(counit A j _).2] at h
    simp [basis,Finsupp.single_apply] at h
  product c i := by rw [diag_mul]; exact lin_app _ _ _

end Cartan

theorem cartanDiagonal : CartanDiagonal := by
  intro p hp A
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨Cartan.diagonal A⟩

namespace Profile
open UniversalHomologySpec MilnorConvolutionSpec MilnorConvolution Cartan
open MilnorSpec (tower xiDeg tauDeg)
open Resolution (lin lin_basis on_basis)
open scoped Classical
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable [Fact p.Prime]

def high (p n : ℕ) (w : Word) : Prop :=
  n ≤ weight p w ∧ ∀ a b : Word, w = a ++ b → a ≠ [] →
    ∃ i : Op p, ev i = delta p a ∧ n ≤ weight p a

/-- Exclude every monomial containing a tower power or exterior
generator whose nonempty prefixes still have weight at least n. -/
def stage (p n : ℕ) : Set (Op p) :=
  {i | ∀ j, divides j i → ∀ w, high p n w → ev j ≠ delta p w}

theorem sum_mono {l r : List ℕ} (h : l.Sublist r) : l.sum ≤ r.sum := by
  induction h <;> simp_all; omega

theorem degree_mono {i j : Op p} (h : divides i j) : i.1 ≤ j.1 := by
  rw [← i.2.property.2.2.2.2,← j.2.property.2.2.2.2]
  exact Nat.add_le_add (sum_mono (h.1.map _)) (sum_mono (h.2.map _))

theorem covers (p n : ℕ) [Fact p.Prime] : Covers (stage p n) n := by
  intro i hi j hj w hw he
  have h := (supported_ev Fact.out j w (by rw [he]; simp [delta])).1
  exact hi.not_ge (hw.1.trans (h.le.trans (degree_mono hj)))

theorem lower {i j : Op p} {n : ℕ} (hi : i ∈ stage p n) (hj : divides j i) :
    j ∈ stage p n :=
  fun k h => hi k ⟨h.1.trans hj.1,h.2.trans hj.2⟩

theorem repr_power (t s : ℕ) (ht : 0 < t) :
    ∃ i : Op p, i.2.val = (List.replicate (p^s) t,[]) ∧
      ev i = delta p ((tower p t).map (p^s * ·)) := by
  have hp : p.Prime := Fact.out
  refine ⟨⟨_,(List.replicate (p^s) t,[]), ?_,List.pairwise_replicate_of_refl,
    by simp,fun _ => rfl,rfl⟩,rfl,?_⟩
  · intro j hj; exact (List.mem_replicate.mp hj).2.symm ▸ ht
  change C p (prod p (X p) (List.replicate (p^s) t)) (U p) = _
  rw [right_unit _ (fun _ => cleanX hp _),← MilnorConvolution.frobeniusTower p hp]
  have cat (m : ℕ) : prod p (X p) (List.replicate m t) = power p (X p t) m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ',← cat_prod _ _ _ (fun _ j _ => cleanDelta (noZero hp j)),ih,
        cons_prod, show prod p (X p) [] = U p from rfl,
        right_unit _ (fun _ => cleanDelta (noZero hp t))]
      rfl
  exact cat _

theorem high_power (s t n : ℕ) (ht : 0 < t) (hn : n < s+t) :
    high p n ((tower p t).map (p^s * ·)) := by
  have hp : p.Prime := Fact.out
  have aux : ∀ a b : Word, (tower p t).map (p^s * ·) = a++b → a ≠ [] →
      ∃ i : Op p, ev i = delta p a ∧ n ≤ weight p a := by
    intro a b e ha
    have hlen := congrArg List.length e
    simp only [List.length_map,Milnor.Pair.tower_len,List.length_append] at hlen
    have hl : 0 < a.length := List.length_pos_iff.mpr ha
    have he : (tower p t).map (p^s * ·) =
        (tower p (t-b.length)).map (p^(s+b.length) * ·) ++ (tower p b.length).map (p^s * ·) := by
      have cut := congrArg (List.map (p^s * ·)) (Milnor.Pair.cut p t b.length (by omega))
      simpa [Milnor.Pair.high,List.map_map,Function.comp_def,pow_add,mul_assoc] using cut.symm
    have ea := (List.append_inj (e.symm.trans he) (by simp [Milnor.Pair.tower_len];omega)).1
    obtain ⟨i,_,hi⟩ := repr_power (p := p) (t-b.length) (s+b.length) (by omega)
    refine ⟨i,hi.trans (by rw [← ea]),?_⟩
    rw [ea]
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show t-b.length ≠ 0 by omega)
    rw [hr,tower,List.map_cons,weight,← pow_add]
    have ge : n ≤ p^(s+b.length+r) := by
      have := Nat.lt_two_pow_self (n := s+b.length+r)
      exact le_trans (by omega : n ≤ 2^(s+b.length+r)) (Nat.pow_le_pow_left hp.two_le _)
    rw [shift]
    split
    · omega
    rw [ite_eq_right (pow_ne_zero _ hp.ne_zero)]
    have := Nat.mul_le_mul_left (2*p^(s+b.length+r)) (show 1 ≤ p-1 by have := hp.two_le; omega)
    omega
  refine ⟨?_,aux⟩
  obtain ⟨_,_,h⟩ := aux _ [] (List.append_nil _).symm (by
    intro e; have := congrArg List.length e; simp [Milnor.Pair.tower_len] at this; omega)
  exact h

theorem high_tau (hp : p ≠ 2) (t n : ℕ) (h : n < t) :
    ∃ i : Op p, i.2.val = ([],[t]) ∧ high p n (tower p t ++ [0]) ∧
      ev i = delta p (tower p t ++ [0]) := by
  have pr : p.Prime := Fact.out
  let i : Op p := ⟨_,([],[t]),by simp,by simp,by simp,fun e => (hp e).elim,rfl⟩
  have ei : ev i = delta p (tower p t ++ [0]) := by
    change C p (U p) (C p (T p t) (U p)) = T p t
    rw [right_unit _ (fun e => (hp e).elim),left_unit _ (fun e => (hp e).elim)]
  have hx : high p n (tower p t) := by
    simpa using high_power (p := p) 0 t n (by omega) (by omega)
  have ge : n ≤ weight p (tower p t ++ [0]) := by rw [weight_cat]; exact hx.1.trans (Nat.le_add_right _ _)
  refine ⟨i,rfl,⟨ge,?_⟩,ei⟩
  intro a b e ha
  cases b using List.reverseRecOn with
  | nil => rw [List.append_nil] at e; subst a; exact ⟨i,ei,ge⟩
  | append_singleton b l =>
    rw [← List.append_assoc] at e
    exact hx.2 a b (List.append_inj_left' e rfl) ha

theorem counts {n : ℕ} {i : Op p} (hi : i ∈ stage p n) (t s : ℕ) (h : n < s+t) :
    i.2.val.1.count t < p^s := by
  by_contra! hle
  have hpos : 0 < p^s := pow_pos (Fact.out : p.Prime).pos _
  have ht := i.2.property.1 t (List.count_pos_iff.mp (hpos.trans_le hle))
  obtain ⟨j,hj,he⟩ := repr_power (p := p) t s ht
  exact hi j (by unfold divides; rw [hj]; exact ⟨List.replicate_sublist_iff.mpr hle,List.nil_sublist _⟩)
    _ (high_power _ _ _ ht h) he

theorem tau_bound {n : ℕ} {i : Op p} (hi : i ∈ stage p n) (t : ℕ) (ht : t ∈ i.2.val.2) :
    t ≤ n := by
  by_contra! h
  have hp : p ≠ 2 := fun e => by rw [i.2.property.2.2.2.1 e] at ht; contradiction
  obtain ⟨j,hj,hh,he⟩ := high_tau hp t n h
  exact hi j (by unfold divides; rw [hj]; exact ⟨List.nil_sublist _,List.singleton_sublist.mpr ht⟩) _ hh he

theorem op_ext (i j : Op p) (e : i.2.val = j.2.val) : i = j := by
  rcases i with ⟨d,x,hx⟩
  rcases j with ⟨d',y,hy⟩
  change x = y at e
  subst y
  have hd := hx.2.2.2.2.symm.trans hy.2.2.2.2
  subst d'
  rfl

theorem stage_finite (p n : ℕ) [Fact p.Prime] : (stage p n).Finite := by
  let code : stage p n → Fin (n+1) → Fin (p^(n+1)) × Bool := fun i t =>
    (⟨i.val.2.val.1.count t.val,counts i.property _ _ (by omega)⟩,decide (t.val ∈ i.val.2.val.2))
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro i j e
  apply Subtype.ext
  apply op_ext
  apply Prod.ext
  · apply List.Perm.eq_of_pairwise' i.val.2.property.2.1 j.val.2.property.2.1
    apply List.perm_iff_count.mpr
    intro t
    by_cases ht : t < n+1
    · exact congrArg (fun z => z.1.val) (congrFun e ⟨t,ht⟩)
    · have hi := counts i.property t 0 (by omega)
      have hj := counts j.property t 0 (by omega)
      simp only [pow_zero] at hi hj
      omega
  · apply List.Pairwise.eq_of_mem_iff i.val.2.property.2.2.1 j.val.2.property.2.2.1
    intro t
    by_cases ht : t < n+1
    · have he := congrArg Prod.snd (congrFun e ⟨t,ht⟩)
      simpa [code] using he
    · exact ⟨fun h => (ht (Nat.lt_succ_of_le (tau_bound i.property t h))).elim,
        fun h => (ht (Nat.lt_succ_of_le (tau_bound j.property t h))).elim⟩

theorem detach (i k : Op p) (h : divides i k) :
    ∃ j : Op p, ∃ c : ZMod p, ev k = c • C p (ev i) (ev j) := by
  have hp : p.Prime := Fact.out
  obtain ⟨l,hl⟩ := h.1.exists_perm_append
  obtain ⟨r,hr⟩ := h.2.exists_perm_append
  let x := sorted l
  let y := sorted r
  have ex : k.2.val.1.Perm (i.2.val.1 ++ x) := hl.trans (List.Perm.append_left _ (sorted_perm l))
  have ey : k.2.val.2.Perm (i.2.val.2 ++ y) := hr.trans (List.Perm.append_left _ (sorted_perm r))
  have pos : ∀ a ∈ x, 0 < a := fun a ha =>
    k.2.property.1 a (ex.mem_iff.mpr (List.mem_append_right _ ha))
  have nd : y.Nodup := (List.nodup_append.mp (ey.nodup_iff.mp k.2.property.2.2.1.nodup)).2.1
  have lt : y.Pairwise (· < ·) :=
    ((sorted_le _).and nd).imp fun e => lt_of_le_of_ne e.1 e.2
  have h2 : p = 2 → y = [] := by
    intro he
    have e := k.2.property.2.2.2.1 he
    rw [e] at ey
    exact (List.append_eq_nil_iff.mp ey.symm.eq_nil).2
  let j : Op p := ⟨_,(x,y),pos,sorted_le _,lt,h2,rfl⟩
  obtain ⟨a,ha⟩ := perm_prod (X p) (fun i j => ⟨1,by rw [one_smul]; exact swap_X hp i _⟩) ex
  have aux : ∃ b : ZMod p, prod p (T p) k.2.val.2 = b • prod p (T p) (i.2.val.2 ++ y) := by
    by_cases he : p = 2
    · exact ⟨1,by rw [k.2.property.2.2.2.1 he,i.2.property.2.2.2.1 he,h2 he,one_smul];rfl⟩
    exact perm_prod _ (fun i j => ⟨-1,swap_T hp he i j⟩) ey
  obtain ⟨b,hb⟩ := aux
  have clean (l : List ℕ) : p = 2 → ∀ a ∈ l, Clean (X p a) :=
    fun _ a _ => cleanDelta (noZero hp a)
  have comm := prod_comm (X p) (T p) x i.2.val.2 (clean x)
    (fun e => by rw [i.2.property.2.2.2.1 e]; simp) (fun a b => swap_X hp a _)
  refine ⟨j,a*b,?_⟩
  let P := prod p (X p)
  let Q := prod p (T p)
  change C p (P k.2.val.1) (Q k.2.val.2) =
    (a*b) • C p (C p (P i.2.val.1) (Q i.2.val.2)) (C p (P x) (Q y))
  unfold P Q
  rw [ha,hb,map_smul (C p),LinearMap.smul_apply,map_smul,mul_smul,
    ← cat_prod _ _ _ (clean x),← cat_prod _ _ _ (fun e => by rw [h2 e];simp),
    assoc,← assoc (prod p (X p) x),comm,assoc (prod p (T p) i.2.val.2),assoc]

theorem prefix_high {n : ℕ} {w a b : Word} (hw : high p n w) (e : w = a ++ b) (ha : a ≠ []) :
    ∃ i : Op p, ev i = delta p a ∧ high p n a := by
  obtain ⟨i,h,h'⟩ := hw.2 a b e ha
  exact ⟨i,h,h',fun x y ex hx => hw.2 x (y++b) (by rw [e,ex,List.append_assoc]) hx⟩

theorem kill (A : Steenrod p) {n : ℕ} {i j k : Op p}
    (hi : i ∈ stage p n) (hj : j ∈ stage p n)
    (w : Word) (hw : high p n w) (hk : ev k = delta p w) :
    A.mul (basis p i) (basis p j) k = 0 := by
  by_cases hi0 : i = oneOp p
  · rw [hi0,(A.unit _).1]
    have h : k ≠ j := by rintro rfl; exact hj k ⟨.refl _,.refl _⟩ w hw hk
    simp [basis,h]
  apply by_words A ((Finsupp.lapply k).comp (A.mul (basis p i))) 0 _ (basis p j)
  intro v hv
  change A.mul (basis p i) (A.word v) k = 0
  let L := (Finsupp.lapply k : Alg p →ₗ[ZMod p] ZMod p).comp (A.mul.flip (A.word v))
  have aux (u : Word) (hu : valid p u) : L (A.word u) = delta p w (u++v) := by
    have h : valid p (u++v) := fun e => by simp [hu e,hv e]
    change A.mul (A.word u) (A.word v) k = _
    rw [A.composite _ _ h,A.pairing _ h]
    exact congrFun hk _
  by_cases h : ∃ a, w = a ++ v
  · obtain ⟨a,ha⟩ := h
    obtain ⟨l,hl,hl'⟩ : ∃ l : Op p, ev l = delta p a ∧ l ≠ i := by
      by_cases he : a = []
      · subst a; exact ⟨oneOp p,one_ev,Ne.symm hi0⟩
      obtain ⟨l,hl,hh⟩ := prefix_high hw ha he
      exact ⟨l,hl,by rintro rfl; exact hi l ⟨.refl _,.refl _⟩ a hh hl⟩
    have eq : L (basis p i) = basis p i l := by
      apply by_words A L (Finsupp.lapply l) _ (basis p i)
      intro u hu
      rw [aux u hu,Finsupp.lapply_apply,A.pairing _ hu]
      change _ = ev l u
      rw [hl,ha]
      simp [delta]
    change L (basis p i) = 0
    rw [eq]; simp [basis,hl']
  · apply by_words A L 0 _ (basis p i)
    intro u hu
    rw [aux u hu]
    exact ite_eq_right (fun e => h ⟨u,e.symm⟩)

theorem support_left (A : Steenrod p) (i : Op p) (r : Op p × Op p)
    (hr : diag A (basis p i) r ≠ 0) : divides r.1 i := by
  have h : coord A r (basis p i) ≠ 0 := by
    rw [← (total_coord A (basis p i)).choose_spec]; exact hr
  exact ((coord_exists A r.1 r.2).choose_spec.2 i h).1

theorem factor_coord (A : Steenrod p) {k i j : Op p} {c : ZMod p}
    (he : ev k = c • C p (ev i) (ev j)) (x : Alg p) :
    x k = c * diag A x (i,j) := by
  apply by_words A (Finsupp.lapply k) (c • ((Finsupp.lapply (i,j)).comp (diag A))) _ x
  intro w hw
  rw [Finsupp.lapply_apply,A.pairing _ hw,LinearMap.smul_apply,LinearMap.comp_apply,diag_word A _ hw,
    Finsupp.lapply_apply,word_coord A _ hw,coord,(coord_exists A i j).choose_spec.1 w hw]
  exact congrFun he w

theorem closed (A : Steenrod p) {n : ℕ} {i j : Op p} (hi : i ∈ stage p n) (hj : j ∈ stage p n)
    (k : Op p) (hk : A.mul (basis p i) (basis p j) k ≠ 0) : k ∈ stage p n := by
  intro l hl w hw he
  obtain ⟨m,c,hc⟩ := detach l k hl
  apply hk
  rw [factor_coord A hc,diag_mul]
  suffices box A (diag A (basis p i)) (diag A (basis p j)) (l,m) = 0 by rw [this,mul_zero]
  let E : Square p →ₗ[ZMod p] ZMod p := Finsupp.lapply (l,m)
  apply eval_zero (E.comp ((box A).flip (diag A (basis p j)))) (diag A (basis p i))
  intro a ha
  apply eval_zero (E.comp (box A (basis p a))) (diag A (basis p j))
  intro b hb
  have h := kill (k := l) A (lower hi (support_left A i a ha)) (lower hj (support_left A j b hb)) w hw he
  simp only [E,LinearMap.comp_apply,box,lin_basis,cross,Finsupp.lapply_apply,
    Finsupp.smul_apply,tensor_apply,h,zero_mul,smul_zero]

end Profile

theorem exhaustion : Exhaustion := by
  intro p hp A k
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨Profile.stage p (k+1), ⟨Profile.stage_finite _ _, Profile.covers _ _ (oneOp p)
    (Nat.zero_lt_succ k),fun _ hi _ hj => Profile.closed A hi hj,
    fun _ hi _ hx hy => Profile.lower hi ⟨hx,hy⟩⟩,fun i hi => Profile.covers _ _ i (by omega)⟩


namespace Tor
open Resolution
open LinearMap (range ker)
variable {N : Representation A}
theorem part_pos (i : Op p) (hi : i ∈ B) (hp : 0 < i.1) (v : V M) :
    part M t (M.act (basis p i) v) ∈ pos M B := by
  apply Restriction.basis_span (T := (pos M B).comap ((part M t).comp (M.act (basis p i)))) v
  intro j _
  rw [Submodule.mem_comap,LinearMap.comp_apply,
    part_of_hom (show hom M _ _ from M.graded i j)]
  split
  · exact Submodule.subset_span ⟨i,hi,hp,basis p j,rfl⟩
  · exact Submodule.zero_mem _

theorem cochain_project {P : FreeTerm A} {f} :
    Cochain P B t f ↔ ker (project P.toRepresentation B t) ≤ ker f := by
  constructor
  · rintro ⟨hg,hb⟩ v hv
    have h : pos P.toRepresentation B ≤ ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,hp,x,rfl⟩
      exact hb i hi hp x
    rw [LinearMap.mem_ker,project,LinearMap.comp_apply,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hv
    have he : f (part P.toRepresentation t v) = f v := by
      apply on_basis (f := f.comp (part P.toRepresentation t)) (g := f) _ v
      intro i
      rw [LinearMap.comp_apply,part,lin_basis]
      split
      · rfl
      · next hn => rw [map_zero,hg i hn]
    rw [LinearMap.mem_ker,← he]
    exact h hv
  · intro h
    constructor
    · intro i hi
      apply h
      rw [LinearMap.mem_ker,project,LinearMap.comp_apply,part,lin_basis,ite_eq_right hi,map_zero]
    · intro i hi hp v
      apply h
      rw [LinearMap.mem_ker,project,LinearMap.comp_apply,Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact part_pos i hi hp v

variable [Fact p.Prime]

theorem factor_linear {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) Y] (g : X →ₗ[ZMod p] Y)
    (f : X →ₗ[ZMod p] ZMod p) (h : ker g ≤ ker f) :
    ∃ k : Y →ₗ[ZMod p] ZMod p, f = k.comp g := by
  obtain ⟨r,hr⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨k,hk⟩ := (f.comp r).exists_extend
  refine ⟨k, LinearMap.ext fun x => ?_⟩
  have he : g (r (g.rangeRestrict x)) = g x :=
    congrArg Subtype.val (LinearMap.congr_fun hr (g.rangeRestrict x))
  have hz := h (show x - r (g.rangeRestrict x) ∈ ker g by
    rw [LinearMap.mem_ker,map_sub,he,sub_self])
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hz
  exact hz.trans (LinearMap.congr_fun hk (g.rangeRestrict x)).symm

theorem to_ext (h : ZeroAt R B s t) {f} (hf : Cycle R B s t f) : Boundary R B t s f := by
  have hc : cycles R B t s ≤ ker f := h.trans (sup_le (by
    rintro _ ⟨v,rfl⟩; exact hf.2 v) (cochain_project.mp hf.1))
  cases s with
  | zero =>
    exact LinearMap.ext fun v => hc (show v ∈ cycles R B t 0 from Submodule.mem_top)
  | succ s =>
    obtain ⟨k,hk⟩ := factor_linear ((q R B s t).comp (R.d s).f) f hc
    refine ⟨k.comp (q R B s t),cochain_project.mpr ?_,hk⟩
    intro v hv
    change k (q R B s t v) = 0
    rw [show q R B s t v = 0 from hv,map_zero]

omit [Fact p.Prime] in
theorem boundary_kills {f} (hf : Boundary R B t s f) : cycles R B t s ≤ ker f := by
  cases s with
  | zero =>
    change f = 0 at hf
    subst f; simp
  | succ s =>
    obtain ⟨g,hg,rfl⟩ := hf
    intro v hv
    exact cochain_project.mp hg hv

theorem zero_iff :
    ZeroAt R B s t ↔ ∀ f, Cycle R B s t f → Boundary R B t s f := by
  refine ⟨fun hz _ => to_ext hz, ?_⟩
  intro h v hv
  by_contra hn
  let T := range (R.d s).f ⊔ ker (q R B s t)
  obtain ⟨f,hf,hv'⟩ := LinearMap.exists_extend_of_notMem
    (0 : T →ₗ[ZMod p] ZMod p) hn 1
  have kill : T ≤ ker f := fun x hx => LinearMap.congr_fun hf ⟨x,hx⟩
  have hc : Cycle R B s t f := ⟨cochain_project.mpr (le_sup_right.trans kill),
    fun x => kill ((show range (R.d s).f ≤ T from le_sup_left) (show (R.d s).f x ∈ range (R.d s).f from ⟨x,rfl⟩))⟩
  have e : f v = 0 := boundary_kills (h f hc) hv
  exact one_ne_zero (hv'.symm.trans e)

end Tor

theorem stage_of_tor (h : FiniteTor) : FiniteStage := by
  intro p hp A M hm D hD ht B hb hk hf R
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := h p hp A M hm D hD ht B hb hk hf R
  exact ⟨a,fun s t e _ => Tor.to_ext (ha s t e)⟩

namespace Periodic
open LinearMap (ker range)
open Resolution
variable {n : ℕ} {e f : ℤ}
theorem empty_iff : EmptyAt (red R B) s t ↔ Tor.ZeroAt R B s t := by
  have eq (v : Chain R s) : closed (red R B) t s v ↔ v ∈ Tor.cycles R B t s := by
    cases s
    · exact iff_of_true trivial Submodule.mem_top
    · rfl
  constructor
  · intro h v hv
    by_contra hn
    apply h v
    refine ⟨(eq v).mpr hv, fun w hw => hn ?_⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨w,rfl⟩,_,hw,add_sub_cancel _ _⟩
  · intro h v hv
    obtain ⟨_,⟨w,rfl⟩,y,hy,he⟩ := Submodule.mem_sup.mp (h ((eq v).mp hv.1))
    exact hv.2 w (by rw [← he,add_sub_cancel_left]; exact hy)

variable {U H I : Layer R}
theorem dd (R : Minimal M) (s : ℕ) (v : Chain R (s+2)) :
    (R.d s).f ((R.d (s+1)).f v) = 0 := by
  rw [← LinearMap.mem_ker,R.exact_s s |>.symm]
  exact ⟨v,rfl⟩

theorem fill (h : EmptyAt U s t) {v : Chain R s} (hv : closed U t s v) :
    ∃ w, v - (R.d s).f w ∈ U s t := by
  by_contra! hn
  exact h v ⟨hv,hn⟩

namespace Step
variable (E : Step U H I e)
include E

theorem le (s : ℕ) (t : ℤ) : U s t ≤ H s t := by rw [E.image]; exact le_sup_left

theorem into (s : ℕ) (t : ℤ) (v : Chain R s) : E.x s v ∈ H s t := by
  rw [E.image]
  exact (show range (E.x s) ≤ U s t ⊔ range (E.x s) from le_sup_right) ⟨v,rfl⟩

theorem zero (h : EmptyAt U 0 t) : EmptyAt H 0 t := by
  intro v hv
  obtain ⟨w,hw⟩ := fill h (v := v) trivial
  exact hv.2 w (E.le 0 t hw)

/-- The connecting map detects any nonzero class if the middle
homology vanishes at its source. -/
theorem down (h : EmptyAt U (s+1) t) {v : Chain R (s+1)} (hv : bad H (s+1) t v) :
    ∃ w, bad I s (t-e) w ∧ (R.d s).f v - E.x s w ∈ U s t := by
  have hc : (R.d s).f v ∈ H s t := hv.1
  rw [E.image] at hc
  obtain ⟨u,hu,_,⟨w,rfl⟩,eq⟩ := Submodule.mem_sup.mp hc
  have hw : (R.d s).f v - E.x s w ∈ U s t := by rw [← eq,add_sub_cancel_right]; exact hu
  refine ⟨w,⟨?_,?_⟩,hw⟩
  · cases s with
    | zero => trivial
    | succ s =>
      have hd := E.stable s t _ hw
      rw [map_sub,dd,E.commute,zero_sub,Submodule.neg_mem_iff] at hd
      apply (E.pre s (t-e) _).mp
      rwa [sub_add_cancel]
  · intro z hz
    have hx := (E.pre s (t-e) _).mpr hz
    rw [sub_add_cancel,map_sub,← E.commute] at hx
    have hc' : closed U t (s+1) (v - E.x (s+1) z) := by
      change (R.d s).f _ ∈ _
      rw [map_sub]
      simpa using (U s t).add_mem hw hx
    obtain ⟨a,ha⟩ := fill h hc'
    apply hv.2 a
    simpa [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using
      (H (s+1) t).add_mem (E.le _ _ ha) (E.into _ t z)

/-- A class lifts through the connecting map if the middle homology
vanishes at its target. -/
theorem up (h : EmptyAt U s (t+e)) {v : Chain R s} (hv : bad I s t v) :
    ∃ w, bad H (s+1) (t+e) w ∧ (R.d s).f w - E.x s v ∈ U s (t+e) := by
  have hc : closed U (t+e) s (E.x s v) := by
    cases s with
    | zero => trivial
    | succ s =>
      change (R.d s).f _ ∈ _
      rw [E.commute]
      exact (E.pre _ _ _).mpr hv.1
  obtain ⟨w,hw⟩ := fill h hc
  have he := (U s (t+e)).neg_mem hw
  rw [neg_sub] at he
  refine ⟨w,⟨?_,?_⟩,he⟩
  · change (R.d s).f _ ∈ _
    simpa using (H s (t+e)).add_mem (E.le _ _ he) (E.into s (t+e) v)
  · intro z hz
    rw [E.image] at hz
    obtain ⟨u,hu,_,⟨b,rfl⟩,eq⟩ := Submodule.mem_sup.mp hz
    have hx : w - (R.d (s+1)).f z - E.x (s+1) b ∈ U (s+1) (t+e) := by
      rw [← eq,add_sub_cancel_right]; exact hu
    have hd := E.stable s _ _ hx
    rw [map_sub,map_sub,dd,sub_zero,E.commute] at hd
    apply hv.2 b
    apply (E.pre _ _ _).mp
    rw [map_sub]
    simpa using (U s (t+e)).add_mem hw hd

end Step

namespace Extension
variable (E : Extension U H e f) {D : ℤ}
theorem tower_end {v : Chain R s} (h : E.tower n s t v) :
    ∃ z, bad H (s+2*n) (t+n*(e+f)) z := by
  induction n generalizing s t with
  | zero => simp only [tower] at h; simpa using (show ∃ z, bad H s t z from ⟨v,h⟩)
  | succ n ih =>
    obtain ⟨w,z,_,_,hz⟩ := h
    rw [show s+2*(n+1) = s+2+2*n by omega,Nat.cast_succ,
        show t+((n:ℤ)+1)*(e+f) = t+f+e+n*(e+f) by ring]
    exact ih hz

include E

theorem conilpotent_of_line (h : Line H D) (hd : e+f < D) : E.Conilpotent := by
  obtain ⟨c,hc⟩ := h
  intro s t v _
  let n := (2*t-D*s-c+1).toNat
  refine ⟨n,fun hn => ?_⟩
  obtain ⟨z,hz⟩ := E.tower_end hn
  apply hc _ _ _ z hz
  push_cast
  have hn' : (2*t-D*s-c+1) ≤ (n:ℤ) := by unfold n;omega
  have hmul := mul_le_mul_of_nonneg_left (show e+f+1 ≤ D by omega) (Int.natCast_nonneg n)
  nlinarith

theorem high (h : Line U D) (hd : D ≤ e+f) : Line H D := by
  obtain ⟨c,hc⟩ := h
  let a := min c (c+2*e-D)
  refine ⟨a,?_⟩
  intro s
  induction s using Nat.twoStepInduction with
  | zero =>
    intro t ht
    exact E.first.zero (hc _ _ (by unfold a at ht;omega))
  | one =>
    intro t ht v hv
    obtain ⟨w,hw,_⟩ := E.first.down (hc 1 t (by unfold a at ht;omega)) hv
    apply E.second.zero _ w hw
    apply hc
    simp at ht ⊢
    unfold a at ht
    omega
  | more s ih _ =>
    intro t ht v hv
    obtain ⟨w,hw,_⟩ := E.first.down (hc (s+2) t (by unfold a at ht;omega)) hv
    obtain ⟨z,hz,_⟩ := E.second.down (hc (s+1) (t-e) (by
      unfold a at ht
      push_cast at ht ⊢
      linarith [min_le_right c (c+2*e-D)])) hw
    apply ih _ _ z hz
    push_cast at ht
    linarith

theorem low (h : Line U D) (hd : e+f ≤ D) (hn : E.Conilpotent) : Line H D := by
  obtain ⟨c,hc⟩ := h
  let a := min (c-2*f) (c+D-2*(f+e))
  refine ⟨a,?_⟩
  intro s t ht v hv
  obtain ⟨n,hn⟩ := hn s t v hv
  apply hn
  clear hn
  induction n generalizing s t with
  | zero => exact hv
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := E.second.up (hc s (t+f) (by unfold a at ht;omega)) hv
    obtain ⟨z,hz,hz'⟩ := E.first.up (hc (s+1) (t+f+e) (by
      push_cast
      unfold a at ht
      linarith [min_le_right (c-2*f) (c+D-2*(f+e))])) hw
    exact ⟨w,z,he,hz',ih _ _ (by push_cast;linarith) _ hz⟩

end Extension

variable {N : Representation A} {C : Set (Op p)}

theorem part_map (F : Map M N) (t : ℤ) (v : V M) :
    F.f (part M t v) = part N t (F.f v) := by
  apply on_basis (f := F.f.comp (part M t)) (g := (part N t).comp F.f) _ v
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    part_of_hom (show hom N (M.deg i) (F.f (basis p i)) from F.graded i)]
  by_cases hi : M.deg i = t <;> simp [part,hi]

theorem map_pos (L : V M →ₗ[ZMod p] V N)
    (hl : ∀ x v, L (M.act x v) = N.act x (L v)) {v} (hv : v ∈ Tor.pos M B) :
    L v ∈ Tor.pos N B := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x h =>
    obtain ⟨i,hi,hp,y,rfl⟩ := h
    exact Submodule.subset_span ⟨i,hi,hp,L y,(hl _ _).symm⟩

theorem part_in_pos {v} (h : v ∈ Tor.pos M B) (t : ℤ) : part M t v ∈ Tor.pos M B := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x h =>
    obtain ⟨i,hi,hp,y,rfl⟩ := h
    exact Tor.part_pos i hi hp y

theorem mem_red (v : Chain R s) :
    v ∈ red R B s t ↔ part (R.P s).toRepresentation t v ∈ Tor.pos _ B := by
  rw [red,LinearMap.mem_ker,Tor.q,Tor.project,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

theorem stable_red (v : Chain R (s+1)) (hv : v ∈ red R B (s+1) t) :
    (R.d s).f v ∈ red R B s t := by
  rw [mem_red,← part_map]
  exact map_pos _ (R.d s).equivariant ((mem_red v).mp hv)

theorem op_map (L : V M →ₗ[ZMod p] V N)
    (hl : ∀ x v, L (M.act x v) = N.act x (L v)) (i : Op p) (k : ℕ) (v : V M) :
    L (op M i k v) = op N i k (L v) := by
  unfold op
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ' (N.act _),Module.End.mul_apply,hl,ih,Module.End.mul_apply]

theorem part_op (M : Representation A) (i : Op p) (k : ℕ) (v : V M) (t : ℤ) :
    part M (t + shift i k) (op M i k v) = op M i k (part M t v) := by
  have one (w : V M) (q : ℤ) :
      part M (q+i.1) (M.act (basis p i) w) = M.act (basis p i) (part M q w) := by
    apply on_basis (f := (part M (q+i.1)).comp (M.act (basis p i)))
      (g := (M.act (basis p i)).comp (part M q)) _ w
    intro j
    rw [LinearMap.comp_apply,LinearMap.comp_apply,
      part_of_hom (show hom M _ _ from M.graded i j),part,lin_basis]
    split_ifs <;> first | rfl | simp | omega
    all_goals omega
  unfold op shift
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,Nat.cast_succ,add_mul,one_mul,
      ← add_assoc,one,ih]

theorem mem_plus (i : Op p) (k : ℕ) (v : Chain R s) :
    v ∈ plus R B i k s t ↔ part (R.P s).toRepresentation t v ∈ augmented _ B i k := by
  let P := (R.P s).toRepresentation
  constructor
  · intro h
    obtain ⟨x,hx,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add]
    refine Submodule.mem_sup.mpr ⟨_,(mem_red x).mp hx,_,⟨part P (t-shift i k) y,?_⟩,rfl⟩
    rw [← part_op,sub_add_cancel]
  · intro h
    obtain ⟨x,hx,_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp h
    refine Submodule.mem_sup.mpr ⟨v - op P i k y,?_,_,⟨y,rfl⟩,sub_add_cancel _ _⟩
    rw [mem_red,map_sub]
    have hpart := congrArg (part P t) he
    rw [map_add,part_of_hom (part_hom (M := P) (t := t) v) t,ite_eq_left rfl] at hpart
    rw [← hpart,add_sub_cancel_right]
    exact part_in_pos hx _

/-- Exactness of a complementary pair of powers modulo B⁺. -/
def ofPair (R : Minimal M) (B : Set (Op p)) (i : Op p) (k l : ℕ)
    (h : ∀ s, ExactPair (R.P s).toRepresentation B i k l) :
    Step (red R B) (plus R B i k) (plus R B i l) (shift i k) where
  x s := op (R.P s).toRepresentation i k
  commute s := op_map _ (R.d s).equivariant i k
  stable _ _ := stable_red
  pre s t v := by rw [mem_red,part_op,mem_plus]; exact h s _
  image _ _ := rfl

open scoped Classical
open Restriction (regular)

def inc (P : FreeTerm A) (g : P.G) : Alg p →ₗ[ZMod p] V P.toRepresentation :=
  P.act.flip (basis p (P.idx (oneOp p,g)))

def extract (P : FreeTerm A) (g : P.G) : V P.toRepresentation →ₗ[ZMod p] Alg p :=
  lin fun j => if (P.idx.symm j).2 = g then basis p (P.idx.symm j).1 else 0

theorem inc_basis (P : FreeTerm A) (g : P.G) (i : Op p) :
    inc P g (basis p i) = basis p (P.idx (i,g)) := P.translate i g

theorem extract_inc (P : FreeTerm A) (g h : P.G) (x : Alg p) :
    extract P g (inc P h x) = if h = g then x else 0 := by
  split_ifs with e
  · apply on_basis (f := (extract P g).comp (inc P h)) (g := LinearMap.id) _ x
    intro i
    rw [LinearMap.comp_apply,inc_basis]
    simp [extract,e]
  · apply on_basis (f := (extract P g).comp (inc P h)) (g := 0) _ x
    intro i
    rw [LinearMap.comp_apply,inc_basis]
    simp [extract,e]

theorem extract_act (P : FreeTerm A) (g : P.G) (x : Alg p) (v : V P.toRepresentation) :
    extract P g (P.act x v) = A.mul x (extract P g v) := by
  apply on_basis (f := (extract P g).comp (P.act x)) (g := (A.mul x).comp (extract P g)) _ v
  intro j
  obtain ⟨⟨i,h⟩,rfl⟩ := P.idx.surjective j
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← inc_basis,
    show P.act x (inc P h (basis p i)) = inc P h (A.mul x (basis p i)) from
      (P.assoc _ _ _).symm,extract_inc,extract_inc]
  split <;> simp

abbrev Family (A : Steenrod p) := ∀ N : Representation A, Submodule (ZMod p) (V N)
def Natural (T : Family A) : Prop :=
  ∀ {M N : Representation A} (L : V M →ₗ[ZMod p] V N),
    (∀ x v, L (M.act x v) = N.act x (L v)) → ∀ v ∈ T M, L v ∈ T N

theorem lift_le {S T : Family A} (hs : Natural S) (ht : Natural T)
    (h : S (regular A) ≤ T (regular A)) (P : FreeTerm A) :
    S P.toRepresentation ≤ T P.toRepresentation := by
  intro v hv
  let F := v.support.image fun j => (P.idx.symm j).2
  let L := fun g => (inc P g).comp (extract P g)
  have e : (∑ g ∈ F, L g) v = v := by
    rw [← sub_eq_zero]
    refine eval_zero ((∑ g ∈ F, L g) - LinearMap.id) v ?_
    intro j hj
    rw [LinearMap.sub_apply,sub_eq_zero]
    obtain ⟨⟨i,b⟩,rfl⟩ := P.idx.surjective j
    have hb : b ∈ F := Finset.mem_image.mpr
      ⟨_,Finsupp.mem_support_iff.mpr hj,by simp⟩
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem b hb]
    · rw [← inc_basis]
      simp [L,extract_inc]
    · intro g _ hg
      rw [← inc_basis]
      simp [L,extract_inc,Ne.symm hg]
  rw [← e, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro g _
  have he := hs (M := P.toRepresentation) (N := regular A)
    (extract P g) (extract_act P g) v hv
  exact ht (M := regular A) (N := P.toRepresentation) (inc P g)
    (fun x y => P.assoc x y _) _ (h he)

theorem natPos (B : Set (Op p)) : Natural (A := A) (fun M => Tor.pos M B) :=
  fun L h _ hv => map_pos L h hv

theorem natAug (B : Set (Op p)) (i : Op p) (k : ℕ) :
    Natural (A := A) (fun M => augmented M B i k) := by
  intro M N L hl v hv
  obtain ⟨x,hx,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,op_map L hl]
  exact Submodule.mem_sup.mpr ⟨_,map_pos L hl hx,_,⟨_,rfl⟩,rfl⟩

theorem lift_pair {i : Op p} {l : ℕ} (h : ExactPair (regular A) B i k l) (P : FreeTerm A) :
    ExactPair P.toRepresentation B i k l := by
  let S : Family A := fun N => (Tor.pos N B).comap (op N i k)
  have hs : Natural S := by
    intro M N L hl v hv
    change op N i k (L v) ∈ Tor.pos N B
    rw [← op_map L hl]
    exact map_pos L hl hv
  exact fun _ => ⟨fun hv => lift_le hs (natAug B i l) (fun v => (h v).mp) P hv,
    fun hv => lift_le (natAug B i l) hs (fun v => (h v).mpr) P hv⟩

theorem Cyclic.eq_plus (R : Minimal M) {i : Op p} {l : ℕ} (h : Cyclic A B C i l) :
    red R C = plus R B i 1 := by
    funext s t
    apply le_antisymm
    · intro v hv
      rw [mem_plus]
      exact lift_le (natPos C) (natAug B i 1) h.generated.le (R.P s) ((mem_red v).mp hv)
    · intro v hv
      rw [mem_red]
      exact lift_le (natAug B i 1) (natPos C) h.generated.ge (R.P s) ((mem_plus i 1 v).mp hv)

def cyclicExtension (R : Minimal M) {i : Op p} {l : ℕ} (h : Cyclic A B C i l) :
    Extension (red R B) (red R C) (shift i 1) (shift i l) := by
  rw [h.eq_plus R]
  exact ⟨_,ofPair R B i 1 l (fun s => lift_pair h.left _),
    ofPair R B i l 1 (fun s => lift_pair h.right _)⟩

theorem base (R : Minimal M) (h : ∀ i ∈ B, i.1 = 0) : Acyclic (red R B) := by
  intro s t v hv
  have hc : (R.d s).f v ∈ red R B s t := hv.1
  rw [mem_red,← part_map] at hc
  have hp : Tor.pos (R.P s).toRepresentation B = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,hp,_⟩
    exact absurd (h i hi) (ne_of_gt hp)
  rw [hp,Submodule.mem_bot,← LinearMap.mem_ker,← R.exact_s] at hc
  obtain ⟨w,hw⟩ := hc
  apply hv.2 w
  rw [mem_red,map_sub,hw,part_of_hom (part_hom (t := t) v) t,ite_eq_left rfl,sub_self]
  exact zero_mem _

theorem acyclic_line (hm : Finite M.I) (h : Acyclic (red R B)) (D : ℤ) :
    Line (red R B) D := by
  obtain ⟨m,hm⟩ := (Set.finite_range M.deg).bddBelow
  refine ⟨2*m,?_⟩
  rintro (_|s) t ht
  · intro v hv
    simp at ht
    have hz : R.aug.f (part _ t v) = 0 := by
      rw [part_map]
      ext j
      by_contra hn
      have he := part_hom (M := M) (t := t) (R.aug.f v) j hn
      have hb : m ≤ M.deg j := hm (Set.mem_range_self _)
      omega
    rw [← LinearMap.mem_ker,← R.exact₀] at hz
    obtain ⟨w,hw⟩ := hz
    apply hv.2 w
    rw [mem_red,map_sub,hw,part_of_hom (part_hom (t := t) v) t,ite_eq_left rfl,sub_self]
    exact zero_mem _
  · exact h s t

theorem onto_pos (R : Minimal M) {v} (hv : v ∈ Tor.pos M B) :
    ∃ w ∈ Tor.pos (R.P 0).toRepresentation B, R.aug.f w = v := by
  induction hv using Submodule.span_induction with
  | zero => exact ⟨0,zero_mem _,map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨_,add_mem ha hb,map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    exact ⟨_,Submodule.smul_mem _ c ha,map_smul _ _ _⟩
  | mem x hx =>
    obtain ⟨i,hi,hp,y,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := R.onto y
    exact ⟨_,Submodule.subset_span ⟨i,hi,hp,z,rfl⟩,R.aug.equivariant _ _⟩

theorem first_empty {i : Op p} {l : ℕ} (h : Acyclic (red R B))
    (ha : ExactPair (regular A) B i k l) (hm : ExactPair M B i k l) (t : ℤ) :
    EmptyAt (plus R B i k) 1 t := by
  let E := ofPair R B i k l fun s => lift_pair ha _
  intro v hv
  obtain ⟨w,hw,he⟩ := E.down (h 0 t) hv
  let P := (R.P 0).toRepresentation
  let q := t - shift i k
  have ha0 : R.aug.f ((R.d 0).f v) = 0 := by
    rw [← LinearMap.mem_ker,← R.exact₀]
    exact ⟨v,rfl⟩
  change (R.d 0).f v - op P i k w ∈ red R B 0 t at he
  have hb := map_pos _ R.aug.equivariant ((mem_red _).mp he)
  rw [part_map,map_sub,ha0,zero_sub,map_neg,Submodule.neg_mem_iff,
    op_map _ R.aug.equivariant,← sub_add_cancel t (shift i k),part_op] at hb
  have hc : R.aug.f (part P q w) ∈ augmented M B i l := by
    rw [part_map]
    exact (hm _).mp hb
  obtain ⟨x,hx,_,⟨y,rfl⟩,heq⟩ := Submodule.mem_sup.mp hc
  obtain ⟨a,ha,rfl⟩ := onto_pos R hx
  obtain ⟨b,rfl⟩ := R.onto y
  have hz : part P q w - (a + op P i l b) ∈ range (R.d 0).f := by
    rw [R.exact₀,LinearMap.mem_ker,map_sub,map_add,op_map _ R.aug.equivariant,heq,sub_self]
  obtain ⟨u,hu⟩ := hz
  apply hw.2 u
  rw [mem_plus,map_sub,hu,map_sub,part_of_hom (part_hom (M := P) (t := q) w) q,
    ite_eq_left rfl,sub_sub_cancel]
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,part_in_pos ha _,_,
    ⟨part P (q-shift i l) b,by rw [← part_op,sub_add_cancel]⟩,rfl⟩

theorem plus_acyclic {i : Op p} {l : ℕ} (h : Acyclic (red R B))
    (ha : ExactPair (regular A) B i k l) (hb : ExactPair (regular A) B i l k)
    (hm : ExactPair M B i k l) (hn : ExactPair M B i l k) : Acyclic (plus R B i k) := by
  let E := ofPair R B i k l fun s => lift_pair ha _
  let F := ofPair R B i l k fun s => lift_pair hb _
  intro s
  induction s using Nat.twoStepInduction with
  | zero => exact first_empty h ha hm
  | one =>
    intro t v hv
    obtain ⟨w,hw,_⟩ := E.down (h 1 t) hv
    exact first_empty h hb hn _ w hw
  | more s ih _ =>
    intro t v hv
    obtain ⟨w,hw,_⟩ := E.down (h _ _) hv
    obtain ⟨z,hz,_⟩ := F.down (h _ _) hw
    exact ih _ z hz

/-- Exactness for the generator implies exactness for the complementary
power, even after taking B-indecomposables. -/
theorem reverse_pair {i : Op p} {l : ℕ} (h : ExactPair M B i 1 l) :
    ExactPair M B i l 1 := by
  let X := M.act (basis p i)
  have hX (v : V M) : X v ∈ Tor.pos M B ↔ v ∈ Tor.pos M B ⊔ range (X ^ l) := by
    simpa [X,op,augmented] using h v
  have sub (v : V M) (hv : v ∈ Tor.pos M B) : X v ∈ Tor.pos M B :=
    (hX _).mpr (Submodule.mem_sup_left hv)
  have stable (n : ℕ) (v : V M) (hv : v ∈ Tor.pos M B) : (X^n) v ∈ Tor.pos M B := by
    induction n with
    | zero => exact hv
    | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact sub _ ih
  have aux (n : ℕ) (hn : n ≤ l) (v : V M) (hv : (X^n) v ∈ Tor.pos M B) :
      v ∈ Tor.pos M B ⊔ range X := by
    induction n generalizing v with
    | zero => exact Submodule.mem_sup_left hv
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply] at hv
      obtain ⟨a,ha,_,⟨b,rfl⟩,he⟩ := Submodule.mem_sup.mp ((hX _).mp hv)
      have he' : (X^n) (v - X ((X^(l-(n+1))) b)) ∈ Tor.pos M B := by
        rw [map_sub,← Module.End.mul_apply,← Module.End.mul_apply,← pow_succ,
          ← pow_add,show n+1+(l-(n+1)) = l by omega,← he,add_sub_cancel_right]
        exact ha
      simpa using (Tor.pos M B ⊔ range X).add_mem (ih (by omega) _ he')
        (Submodule.mem_sup_right (show X ((X^(l-(n+1))) b) ∈ range X from ⟨_,rfl⟩))
  intro v
  unfold augmented op
  rw [pow_one]
  refine ⟨aux l le_rfl v,?_⟩
  intro hv
  obtain ⟨a,ha,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  change (X^l) (a + X b) ∈ Tor.pos M B
  rw [map_add,← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply]
  exact add_mem (stable l _ ha) ((hX _).mpr (Submodule.mem_sup_right ⟨_,rfl⟩))

theorem cyclic_acyclic {i : Op p} {l : ℕ} (h : Cyclic A B C i l)
    (hb : Acyclic (red R B)) (hm : ExactPair M B i 1 l) : Acyclic (red R C) := by
  rw [h.eq_plus R]
  exact plus_acyclic hb h.left h.right hm (reverse_pair hm)

theorem single_acyclic (R : Minimal M) {i : Op p} {l : ℕ} (h : Cyclic A ∅ C i l)
    (hm : ker (M.act (basis p i)) = range (M.act (basis p i) ^ l)) :
    Acyclic (red R C) := by
  apply cyclic_acyclic h (base R (by simp))
  intro v
  have he : Tor.pos M ∅ = ⊥ := by simp [Tor.pos]
  rw [augmented,he,bot_sup_eq,op,pow_one,Submodule.mem_bot,← LinearMap.mem_ker,hm]
  rfl

/-- On a cyclic subalgebra, contraction at the highest nonzero power
detects indecomposables. This works for both possible heights. -/
theorem cyclic_single (hp : p.Prime) {i b : Op p} {l : ℕ}
    (hc : FiniteHopf A C) (hb : b ∈ C)
    (hg : Tor.pos (regular A) C = range (A.mul (basis p i)))
    (ht : ∃ c : ZMod p, c ≠ 0 ∧
      (A.mul (basis p i))^l = c • A.mul (basis p b))
    (hz : (A.mul (basis p i))^(l+1) = 0) : Cyclic A ∅ C i l := by
  have : Fact p.Prime := ⟨hp⟩
  let X := A.mul (basis p i)
  obtain ⟨D⟩ := cartanDiagonal p hp A
  obtain ⟨L,hL⟩ := contractions hc D b hb
  obtain ⟨c,hn,ht⟩ := ht
  have detect (v : Alg p) (hv : (X^l) v = 0) : v ∈ range X := by
    have he : L (A.mul (basis p b) v) = (decomposables A C).mkQ v := by
      apply on_basis (f := L.comp (A.mul (basis p b))) (g := (decomposables A C).mkQ) _ v
      intro j
      rw [LinearMap.comp_apply,hL b hb le_rfl,ite_eq_left rfl]
      rfl
    unfold X at hv
    rw [ht,LinearMap.smul_apply,smul_eq_zero] at hv
    rw [hv.resolve_left hn,map_zero,eq_comm,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
    change v ∈ range (A.mul (basis p i))
    rw [← hg]
    refine (show decomposables A C ≤ Tor.pos (regular A) C from ?_) he
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,k,hp,rfl⟩
    exact Submodule.subset_span ⟨j,hj,hp,basis p k,rfl⟩
  have lift (n : ℕ) (hw : n ≤ l) (v : Alg p) (hv : X v = 0) : v ∈ range (X^n) := by
    induction n with
    | zero => exact ⟨v,rfl⟩
    | succ n ih =>
      obtain ⟨w,rfl⟩ := ih (by omega)
      have hw' : (X^l) w = 0 := by
        rw [← Module.End.mul_apply,← pow_succ'] at hv
        rw [show l = l-(n+1)+(n+1) by omega,pow_add,Module.End.mul_apply,hv,map_zero]
      obtain ⟨u,rfl⟩ := detect w hw'
      exact ⟨u,by rw [pow_succ,Module.End.mul_apply]⟩
  have he : Tor.pos (regular A) ∅ = ⊥ := by simp [Tor.pos]
  have hh : ExactPair (regular A) ∅ i 1 l := by
    intro v
    rw [augmented,he,bot_sup_eq,Submodule.mem_bot,op,pow_one]
    refine ⟨lift l le_rfl v,?_⟩
    rintro ⟨w,rfl⟩
    change X ((X^l) w) = 0
    rw [← Module.End.mul_apply,← pow_succ',show X^(l+1) = 0 from hz]
    rfl
  refine ⟨?_,hh,reverse_pair hh⟩
  rw [augmented,he,bot_sup_eq,op,pow_one]
  exact hg

theorem exterior_acyclic (hp : p.Prime) (R : Minimal M) {i : Op p} (hi : 0 < i.1)
    (hc : FiniteHopf A {oneOp p,i})
    (hm : ker (M.act (basis p i)) = range (M.act (basis p i))) :
    Acyclic (red R {oneOp p,i}) := by
  have hg : Tor.pos (regular A) {oneOp p,i} = range (A.mul (basis p i)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,hp,v,rfl⟩
      rcases Set.mem_insert_iff.mp hj with rfl|hj
      · exact absurd hp (lt_irrefl 0)
      · rw [Set.mem_singleton_iff] at hj
        subst j
        exact ⟨v,rfl⟩
    · rintro _ ⟨v,rfl⟩
      exact Submodule.subset_span ⟨i,by simp,hi,v,rfl⟩
  have hz : A.mul (basis p i) (basis p i) = 0 := by
    ext j
    by_contra h
    have hd := A.graded i i j h
    have hj := hc.2.2.1 i (by simp) i (by simp) j h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hj
    rcases hj with rfl|rfl <;> simp [oneOp] at hd <;> omega
  have : Fact p.Prime := ⟨hp⟩
  apply single_acyclic R (l := 1) (i := i) _ (by simpa using hm)
  apply cyclic_single hp hc (b := i) (by simp) hg ⟨1,one_ne_zero,by simp⟩
  apply LinearMap.ext
  intro x
  rw [pow_succ,pow_one,Module.End.mul_apply,← A.assoc,hz,map_zero]

theorem Extension.acyclic (E : Extension U H e f) (hu : Acyclic U)
    (hn : E.Conilpotent) : Acyclic H := by
  intro s t v hv
  obtain ⟨n,hn⟩ := hn _ _ _ hv
  apply hn
  clear hn
  induction n generalizing s t with
  | zero => exact hv
  | succ n ih =>
    obtain ⟨w,hw,he⟩ := E.second.up (hu _ _) hv
    obtain ⟨z,hz,hz'⟩ := E.first.up (hu _ _) hw
    exact ⟨w,z,he,hz',ih _ _ _ hz⟩

theorem tor_of_line {D : ℕ} (h : Line (red R B) (2*(D:ℤ))) :
    ∃ a : ℤ, ∀ s : ℕ, ∀ t : ℤ, t < (D:ℤ)*s + a → Tor.ZeroAt R B s t := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c/2,fun s t ht => empty_iff.mp (hc s t ?_)⟩
  rw [mul_assoc]
  omega

namespace Relative

/-- An operation in C whose right multiples by positive elements of C
are all killed by φ. -/
def Socle (A : Steenrod p) (C : Set (Op p)) (φ : Alg p →ₗ[ZMod p] ZMod p) (b : Op p) :=
  ∀ j ∈ C, 0 < j.1 → φ (A.mul (basis p b) (basis p j)) = 0

/-- Lift a scalar functional on C and a functional on indecomposables
to a single functional on a free term. -/
 
theorem lift_regular (hp : p.Prime) (hc : FiniteHopf A C)
    (φ h : Alg p →ₗ[ZMod p] ZMod p)
    (hh : ∀ j ∈ C, 0 < j.1 → ∀ v, h (A.mul (basis p j) v) = 0) :
    ∃ H : Alg p →ₗ[ZMod p] ZMod p, ∀ b ∈ C, Socle A C φ b →
      ∀ v, H (A.mul (basis p b) v) = φ (basis p b) * h v := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨J,x,_,E,_,he⟩ := freeness cartanDiagonal p hp A C hc
  let H := (lin (p := p) fun z : C × J => φ (basis p z.1.val) * h (x z.2)).comp E.symm.toLinearMap
  have aux (j : J) (v : Alg p) (hv : ∀ i, v i ≠ 0 → i ∈ C) :
      H (A.mul v (x j)) = φ v * h (x j) := by
    refine Cartan.agree (H.comp (A.mul.flip (x j))) (φ.smulRight (h (x j))) v ?_
    intro i hi
    change H (A.mul (basis p i) (x j)) = φ (basis p i) * h (x j)
    rw [← he ⟨i,hv i hi⟩ j]
    simp [H]
  refine ⟨H,?_⟩
  intro b hb hs v
  obtain ⟨w,rfl⟩ := E.surjective v
  apply on_basis (f := (H.comp (A.mul (basis p b))).comp E.toLinearMap)
    (g := (φ (basis p b) • h).comp E.toLinearMap) _ w
  rintro ⟨j,k⟩
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearMap.smul_apply,smul_eq_mul,he]
  rw [← A.assoc,aux k _ (hc.2.2.1 b hb j.val j.property)]
  by_cases hj : 0 < j.val.1
  · rw [hs _ j.property hj,hh _ j.property hj,zero_mul,mul_zero]
  · rw [op_zero hp j.val (by omega),(A.unit _).1,(A.unit _).2]

theorem lift_term (hp : p.Prime) (hc : FiniteHopf A C)
    {P : FreeTerm A} (φ : Alg p →ₗ[ZMod p] ZMod p)
    {h : V P.toRepresentation →ₗ[ZMod p] ZMod p} (hh : Cochain P C t h) :
    ∃ H : V P.toRepresentation →ₗ[ZMod p] ZMod p, ∀ b ∈ C, Socle A C φ b →
      ∀ v, H (P.act (basis p b) v) = φ (basis p b) * h v := by
  have aux (g : P.G) := lift_regular hp hc φ (h.comp (inc P g)) (by
    intro j hj hpos v
    change h (P.act (A.mul (basis p j) v) _) = 0
    rw [P.assoc,hh.2 _ hj hpos])
  choose L hl using aux
  let H := lin (p := p) fun j : P.I =>
    L (P.idx.symm j).2 (basis p (P.idx.symm j).1)
  have he (g : P.G) (x : Alg p) : H (inc P g x) = L g x := by
    apply on_basis (f := H.comp (inc P g)) (g := L g) _ x
    intro i
    rw [LinearMap.comp_apply,inc_basis]
    simp [H]
  refine ⟨H,?_⟩
  intro b hb hs v
  apply on_basis (f := H.comp (P.act (basis p b))) (g := φ (basis p b) • h) _ v
  intro j
  obtain ⟨⟨i,g⟩,rfl⟩ := P.idx.surjective j
  rw [LinearMap.comp_apply,← inc_basis,
    show P.act (basis p b) (inc P g (basis p i)) = inc P g (A.mul (basis p b) (basis p i))
      from (P.assoc _ _ _).symm,he,hl _ b hb hs]
  rfl

abbrev Dual (P : FreeTerm A) := V P.toRepresentation →ₗ[ZMod p] ZMod p

def Kills {P : FreeTerm A} (g : Dual P) (b : Op p) : Prop :=
  ∀ v, g (P.act (basis p b) v) = 0

def Active (C : Set (Op p)) {P : FreeTerm A} (g : Dual P) (b : Op p) : Prop :=
  b ∈ C ∧ 0 < b.1 ∧ ¬ Kills g b

theorem higher {P : FreeTerm A} {g : Dual P} (hc : FiniteHopf A C)
    {b : Op p} (hb : b ∈ C) (h : ∀ j, Active C g j → j.1 ≤ b.1)
    (i : Op p) (hi : i ∈ C) (hp : 0 < i.1) (v : V P.toRepresentation) :
    g (P.act (basis p b) (P.act (basis p i) v)) = 0 := by
  rw [← P.assoc]
  apply eval_zero (g.comp (P.act.flip v))
  intro j hj
  have hd := A.graded b i j hj
  have hk : Kills g j := by
    by_contra hn
    have := h j ⟨hc.2.2.1 b hb i hi j hj,by omega,hn⟩
    omega
  exact hk v

theorem eval_part {P : FreeTerm A} {g : Dual P} (hg : Cochain P B t g)
    (v : V P.toRepresentation) : g (part P.toRepresentation t v) = g v := by
  apply on_basis (f := g.comp (part P.toRepresentation t)) (g := g) _ v
  intro i
  rw [LinearMap.comp_apply,part,lin_basis]
  split
  · rfl
  · next hn => rw [map_zero,hg.1 i hn]

theorem project_kills {P : FreeTerm A} {g : Dual P} {i : Op p} (h : Kills g i) (t : ℤ) :
    Kills (g.comp (part P.toRepresentation t)) i := by
  intro v
  apply on_basis (f := (g.comp (part P.toRepresentation t)).comp (P.act (basis p i)))
    (g := 0) _ v
  intro j
  rw [LinearMap.comp_apply,LinearMap.comp_apply,
    part_of_hom (show hom P.toRepresentation _ _ from P.graded i j)]
  split
  · exact h _
  · exact map_zero g

theorem fix_one (hBC : B ⊆ C) (hp : p.Prime) (hc : FiniteHopf A C)
    {f : Dual (R.P (s+1))} (hf : Cycle R C (s+1) t f)
    {g : Dual (R.P s)} (hg : Cochain (R.P s) B t g) (he : f = g.comp (R.d s).f)
    {b : Op p} (hb : Active C g b) (hmax : ∀ j, Active C g j → j.1 ≤ b.1)
    (hz : Tor.ZeroAt R C s (t-b.1)) :
    ∃ u : Dual (R.P s), Cochain (R.P s) B t u ∧ f = u.comp (R.d s).f ∧
      Kills u b ∧ ∀ j ∈ C, Kills g j → Kills u j := by
  have : Fact p.Prime := ⟨hp⟩
  let G := g.comp ((R.P s).act (basis p b))
  have hcy : Cycle R C s (t-b.1) G := by
    refine ⟨⟨?_,higher hc hb.1 hmax⟩,?_⟩
    · intro j hj
      apply eval_zero g
      intro k hk
      have := (R.P s).graded b j k hk
      exact hg.1 _ (by omega)
    · intro v
      unfold G
      rw [LinearMap.comp_apply,← (R.d s).equivariant,← LinearMap.comp_apply,← he]
      exact hf.1.2 b hb.1 hb.2.1 v
  have hbound := Tor.to_ext hz hcy
  obtain ⟨w,hw⟩ := not_forall.mp hb.2.2
  cases s with
  | zero => exact (hw (LinearMap.congr_fun (show G = 0 from hbound) w)).elim
  | succ s =>
    obtain ⟨h,hh,heh⟩ := hbound
    let φ := g.comp ((R.P (s+1)).act.flip w)
    obtain ⟨H,hH⟩ := lift_term hp hc φ hh
    have hs : Socle A C φ b := by
      intro j hj hp
      change g ((R.P (s+1)).act (A.mul _ _) w) = 0
      rw [Representation.assoc]
      exact higher hc hb.1 hmax j hj hp w
    let a := (φ (basis p b))⁻¹
    let u := g - a • (H.comp (R.d s).f)
    have hu (i : Op p) (hi : i ∈ C) (hi' : Socle A C φ i) (v : Chain R (s+1)) :
        u ((R.P (s+1)).act (basis p i) v) =
          g ((R.P (s+1)).act (basis p i) v) - a * (φ (basis p i) * h ((R.d s).f v)) := by
      simp only [u,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
        smul_eq_mul,(R.d s).equivariant,hH i hi hi']
    have hk (i : Op p) (hi : i ∈ C) (hi' : Kills g i) : Kills u i := by
      have hsi : Socle A C φ i := by
        intro j _ _
        change g ((R.P (s+1)).act (A.mul _ _) w) = 0
        rw [Representation.assoc,hi']
      intro v
      rw [hu i hi hsi,show φ (basis p i) = 0 from hi' w,hi',zero_mul,mul_zero,sub_zero]
    have hbk : Kills u b := by
      intro v
      have hn : φ (basis p b) ≠ 0 := hw
      rw [hu b hb.1 hs,← mul_assoc,show a * φ (basis p b) = 1 from inv_mul_cancel₀ hn,
          one_mul,sub_eq_zero]
      exact LinearMap.congr_fun heh v
    refine ⟨u.comp (part _ t),⟨?_,?_⟩,?_,project_kills hbk t,
      fun j hj hgj => project_kills (hk j hj hgj) t⟩
    · intro j hj
      rw [LinearMap.comp_apply,part,lin_basis,ite_eq_right hj,map_zero]
    · intro j hj hjp
      exact project_kills (hk j (hBC hj) (hg.2 j hj hjp)) t
    · apply LinearMap.ext
      intro v
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← part_map]
      simp only [u,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,dd,
        map_zero,smul_zero,sub_zero]
      rw [← LinearMap.comp_apply,← he,eval_part hf.1]

theorem correct (hp : p.Prime) (hc : FiniteHopf A C) (hBC : B ⊆ C)
    {f : Dual (R.P (s+1))} (hf : Cycle R C (s+1) t f)
    (hz : ∀ b ∈ C, b ∉ B → Tor.ZeroAt R C s (t-b.1))
    (hg : Boundary R B t (s+1) f) : Boundary R C t (s+1) f := by
  obtain ⟨g,hg,he⟩ := hg
  suffices ∀ S : Finset (Op p), ∀ g : Dual (R.P s), Cochain (R.P s) B t g →
      f = g.comp (R.d s).f → (∀ i, Active C g i → i ∈ S) → Boundary R C t (s+1) f by
    exact this hc.1.toFinset g hg he (fun i hi => (hc.1.mem_toFinset).mpr hi.1)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro g hg he hS
    let T := S.filter (Active C g)
    by_cases ht : T.Nonempty
    · obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image T (fun i => i.1) ht
      obtain ⟨hbs,ha⟩ := Finset.mem_filter.mp hb
      have hn : b ∉ B := fun h => ha.2.2 (hg.2 b h ha.2.1)
      obtain ⟨u,hu,he',hk,hk'⟩ := fix_one hBC hp hc hf hg he ha
        (fun i hi => hmax _ (Finset.mem_filter.mpr ⟨hS i hi,hi⟩)) (hz b ha.1 hn)
      apply ih (S.erase b) (Finset.erase_ssubset hbs) u hu he'
      intro i hi
      refine Finset.mem_erase.mpr ⟨?_,hS i ⟨hi.1,hi.2.1,fun h => hi.2.2 (hk' i hi.1 h)⟩⟩
      rintro rfl
      exact hi.2.2 hk
    · refine ⟨g,⟨hg.1,?_⟩,he⟩
      intro i hi hip
      change Kills g i
      by_contra hn
      have ha : Active C g i := ⟨hi,hip,hn⟩
      exact ht ⟨i,Finset.mem_filter.mpr ⟨hS i ha,ha⟩⟩

/-- Change of rings at a single bidegree, for an arbitrary inclusion.
Only the larger stage needs to be a finite Hopf subalgebra. -/
theorem change (hp : p.Prime) (hc : FiniteHopf A C) (hBC : B ⊆ C)
    (h : Tor.ZeroAt R B s t)
    (hz : ∀ n, s = n+1 → ∀ b ∈ C, b ∉ B → Tor.ZeroAt R C n (t-b.1)) :
    Tor.ZeroAt R C s t := by
  have : Fact p.Prime := ⟨hp⟩
  apply Tor.zero_iff.mpr
  intro f hf
  have hb := Tor.to_ext h (f := f)
    ⟨⟨hf.1.1,fun j hj => hf.1.2 j (hBC hj)⟩,hf.2⟩
  cases s with
  | zero => exact hb
  | succ n => exact correct hp hc hBC hf (hz n rfl) hb

theorem line (hp : p.Prime) (hc : FiniteHopf A C) (hBC : B ⊆ C)
    {D : ℤ} (hd : ∀ b ∈ C, b ∉ B → D ≤ 2*(b.1:ℤ))
    (h : Line (red R B) D) : Line (red R C) D := by
  obtain ⟨c,hc'⟩ := h
  refine ⟨c,?_⟩
  intro s
  induction s with
  | zero =>
    intro t ht
    exact empty_iff.mpr (change hp hc hBC (empty_iff.mp (hc' _ _ ht)) (by simp))
  | succ s ih =>
    intro t ht
    apply empty_iff.mpr
    apply change hp hc hBC (empty_iff.mp (hc' _ _ ht))
    intro n he b hb hn
    obtain rfl := Nat.succ.inj he
    apply empty_iff.mp
    apply ih
    push_cast at ht
    linarith [hd b hb hn]

end Relative

end Periodic

namespace Exterior
open Cartan Resolution MilnorConvolutionSpec MilnorConvolution UniversalHomologySpec
open Profile (detach factor_coord support_left op_ext)
open scoped Classical
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable [Fact p.Prime] {x i j : Op p}

theorem diag_degree (A : Steenrod p) {k : Op p} (h : diag A (basis p k) (i,j) ≠ 0) :
    k.1 = i.1 + j.1 := by
  by_contra hn
  apply h
  let L := (Finsupp.lapply (i,j) : Square p →ₗ[ZMod p] ZMod p).comp (diag A)
  let P := part (regular A) k.1
  have hz : (L.comp P) (basis p k) = 0 := by
    apply by_words A (L.comp P) 0 _ _
    intro w hw
    have hw' : hom (regular A) (weight p w) (A.word w) := by
      intro b hb
      rw [A.pairing _ hw] at hb
      exact congrArg Nat.cast (supported_ev Fact.out b w hb).1.symm
    unfold P; rw [LinearMap.comp_apply,part_of_hom hw']
    split
    · next he =>
      change diag A (A.word w) (i,j) = 0
      rw [diag_word A w hw,word_coord A w hw,coord,(coord_exists A i j).choose_spec.1 _ hw]
      by_contra hne
      have hh := (closure p Fact.out _ _ _ _ (supported_ev Fact.out i)
        (supported_ev Fact.out j)).1 w hne
      omega
    · exact map_zero L
  simpa [P,part,regular,L] using hz

theorem diag_right (A : Steenrod p) {k : Op p} (h : diag A (basis p k) (i,j) ≠ 0) :
    divides j k := by
  replace h : coord A (i,j) (basis p k) ≠ 0 := by rw [← (total_coord A _).choose_spec]; exact h
  exact ((coord_exists A i j).choose_spec.2 k h).2

theorem diag_zero (A : Steenrod p) (h : C p (ev i) (ev j) = 0) (v : Alg p) :
    diag A v (i,j) = 0 := by
  apply by_words A ((Finsupp.lapply (i,j)).comp (diag A)) 0 _ v
  intro w hw
  change diag A (A.word w) (i,j) = 0
  rw [diag_word A w hw,word_coord A w hw,coord,(coord_exists A i j).choose_spec.1 _ hw,h]
  rfl

theorem Bottom.sub (h : Bottom A B x) (hi : i ∈ B) (hd : divides j i) : j ∈ B :=
  h.hopf.2.2.2 i hi j hd.1 hd.2

theorem Bottom.primitive (h : Bottom A B x) :
    diag A (basis p x) = basis p (x,oneOp p) + basis p (oneOp p,x) := by
  have hx : x ≠ oneOp p := fun e => h.pos.ne' (congrArg Sigma.fst e)
  ext ⟨i,j⟩
  by_cases hi : i = oneOp p
  · subst i; rw [(counit A j _).2]; simp [basis,Finsupp.single_apply,Ne.symm hx]
  by_cases hj : j = oneOp p
  · subst j; rw [(counit A i _).1]; simp [basis,Finsupp.single_apply,Ne.symm hx]
  have hz : diag A (basis p x) (i,j) = 0 := by
    by_contra hn
    have he := diag_degree A hn
    have hm := h.least i (h.sub h.mem (support_left A _ _ hn))
      (Nat.pos_of_ne_zero fun e => hi (op_zero Fact.out _ e))
    exact hj (op_zero Fact.out _ (by omega))
  rw [hz]; simp [basis,hi,hj]

def row (A : Steenrod p) (x : Op p) (v : Alg p) (j : Op p) := diag A v (x,j)

theorem Bottom.row_rest (h : Bottom A B x) (hi : i ∈ B)
    (hr : row A x (basis p i) j ≠ 0) : j ∈ rest B x := by
  refine ⟨h.sub hi (diag_right A hr),?_⟩
  intro hd
  obtain ⟨k,c,hk⟩ := detach x j hd
  apply hr
  apply diag_zero
  rw [hk,map_smul,← Cartan.assoc,h.dual,map_zero,LinearMap.zero_apply,smul_zero]

theorem row_kernel {v : Alg p} (h : ∀ j, row A x v j = 0) (hd : divides x i) : v i = 0 := by
  obtain ⟨k,c,hk⟩ := detach x i hd
  rw [factor_coord A hk,show diag A v (x,k) = 0 from h k,mul_zero]


theorem Bottom.remainder (h : Bottom A B x) (hi : i ∈ rest B x)
    (r : Op p × Op p)
    (hr : (diag A (basis p i) - basis p (oneOp p,i)) r ≠ 0) (l : Op p) :
    A.mul (basis p r.1) (basis p l) x = 0 ∧ A.mul (basis p l) (basis p r.1) x = 0 := by
  have hp := (diagonal A).counitLeft i r hr
  have ne : r.1 ≠ oneOp p := fun e => hp.ne' (congrArg Sigma.fst e)
  have hn : diag A (basis p i) r ≠ 0 := by
    rw [Finsupp.sub_apply,show basis p (oneOp p,i) r = 0 by
      simp [basis,Finsupp.single_apply,show r ≠ (oneOp p,i) from fun e => ne (congrArg Prod.fst e)],
      sub_zero] at hr
    exact hr
  have hd := support_left A _ _ hn
  have hl := h.least _ (h.sub hi.1 hd) hp
  have nx : x ≠ r.1 := fun e => hi.2 (e.symm ▸ hd)
  constructor
  · by_contra hm
    have := A.graded _ _ _ hm
    rw [op_zero Fact.out l (by omega),(A.unit _).2] at hm
    simp [basis,nx] at hm
  · by_contra hm
    have := A.graded _ _ _ hm
    rw [op_zero Fact.out l (by omega),(A.unit _).1] at hm
    simp [basis,nx] at hm

theorem Bottom.strip_left (h : Bottom A B x) (hi : i ∈ rest B x)
    (Y : Square p) (k : Op p) :
    box A (diag A (basis p i)) Y (x,k) = box A (basis p (oneOp p,i)) Y (x,k) := by
  let E : Square p →ₗ[ZMod p] ZMod p := Finsupp.lapply (x,k)
  let F := E.comp ((box A).flip Y)
  change F _ = F _
  rw [← sub_eq_zero,← map_sub]
  apply eval_zero
  intro r hr
  apply eval_zero (E.comp (box A (basis p r))) Y
  intro s _
  simp only [E,LinearMap.comp_apply,box,lin_basis,cross,Finsupp.lapply_apply,
    Finsupp.smul_apply,tensor_apply,(h.remainder hi r hr s.1).1,zero_mul,smul_zero]

theorem Bottom.strip_right (h : Bottom A B x) (hi : i ∈ rest B x)
    (Y : Square p) (k : Op p) :
    box A Y (diag A (basis p i)) (x,k) = box A Y (basis p (oneOp p,i)) (x,k) := by
  let E : Square p →ₗ[ZMod p] ZMod p := Finsupp.lapply (x,k)
  let F := E.comp (box A Y)
  change F _ = F _
  rw [← sub_eq_zero,← map_sub]
  apply eval_zero
  intro r hr
  apply eval_zero (E.comp ((box A).flip (basis p r))) Y
  intro s _
  simp only [E,LinearMap.comp_apply,LinearMap.flip_apply,box,lin_basis,cross,Finsupp.lapply_apply,
    Finsupp.smul_apply,tensor_apply,(h.remainder hi r hr s.1).2,zero_mul,smul_zero]

theorem Bottom.ne (h : Bottom A B x) : x ≠ oneOp p :=
  fun e => h.pos.ne' (congrArg Sigma.fst e)

theorem Bottom.right_mul (h : Bottom A B x) (hi : i ∈ rest B x) (k : Op p) :
    row A x (A.mul (basis p i) (basis p x)) k =
      (-1:ZMod p)^(i.1*x.1) * basis p i k := by
  unfold row
  rw [diag_mul,h.strip_left hi,h.primitive,map_add]
  simp [box,cross,tensor_apply,(A.unit _).1,(A.unit _).2]; simp [basis,h.ne]

theorem Bottom.left_mul (h : Bottom A B x) (hi : i ∈ rest B x) (k : Op p) :
    row A x (A.mul (basis p x) (basis p i)) k = basis p i k := by
  unfold row
  rw [diag_mul,h.strip_right hi,h.primitive,map_add,LinearMap.add_apply]
  simp [box,cross,tensor_apply,(A.unit _).1,(A.unit _).2]; simp [basis,h.ne]; simp [oneOp]

theorem Bottom.rest_hopf (h : Bottom A B x) : FiniteHopf A (rest B x) := by
  refine ⟨h.hopf.1.subset (fun _ hi => hi.1),⟨h.hopf.2.1,?_⟩,?_,?_⟩
  · intro hd
    exact h.pos.not_ge (Profile.degree_mono hd)
  · intro i hi j hj k hk
    refine ⟨h.hopf.2.2.1 i hi.1 j hj.1 k hk,fun hd => hk (row_kernel (A := A) ?_ hd)⟩
    intro l
    unfold row
    rw [diag_mul,h.strip_left hi,h.strip_right hj]
    simp [box,cross,tensor_apply,(A.unit _).1]; simp [basis,h.ne]
  · intro i hi j hj hj'
    exact ⟨h.sub hi.1 ⟨hj,hj'⟩,fun hd => hi.2 ⟨hd.1.trans hj,hd.2.trans hj'⟩⟩
end Exterior
theorem assemble
    (finite : FiniteStage) : MargolisLineSpec.result := by
  intro p hp A
  refine ⟨exhaustion p hp A, ?_⟩
  intro n _ M hm h
  let D := 2*p^n-1
  have pos : 0 < p^n := pow_pos hp.pos _
  have hd : 0 < D := by unfold D; omega
  have he : (D:ℤ) = 2*(p:ℤ)^n-1 := by
    unfold D
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  obtain ⟨R⟩ := resolutions p hp A M hm
  obtain ⟨B,hB,hk⟩ := exhaustion p hp A D
  obtain ⟨a,ha⟩ := finite p hp A M hm D hd (tests_of_margolis hp h) B hB hk
    (freeness cartanDiagonal p hp A B hB) R
  have bound := transfer hp hk (le_refl (D:ℤ)) ha
  rw [he] at bound
  refine ⟨R, ⟨a, fun _ _ ht => vanishes bound ht⟩, ?_⟩
  intro c
  obtain ⟨k,hk'⟩ := approximation bound c
  exact ⟨k, fun B hB hb => ⟨freeness cartanDiagonal p hp A B hB, hk' B hb⟩⟩

theorem reduction (h : FiniteTor) : MargolisLineSpec.result :=
  assemble (stage_of_tor h)

namespace Periodic

/-- The two maps are the actual complementary powers on the resolution. -/
theorem extensionExists {C : Set (Op p)} (R : Minimal M) {i : Op p} {l : ℕ}
    (h : Cyclic A B C i l) :
    ∃ E : Extension (red R B) (red R C) (shift i 1) (shift i l),
      E.middle = plus R B i l ∧
      (∀ s, E.first.x s = op (R.P s).toRepresentation i 1) ∧
      (∀ s, E.second.x s = op (R.P s).toRepresentation i l) := by
  rw [h.eq_plus R]
  exact ⟨⟨_,ofPair R B i 1 l (fun s => lift_pair h.left _),
    ofPair R B i l 1 (fun s => lift_pair h.right _)⟩, rfl, fun _ => rfl, fun _ => rfl⟩

end Periodic
end IndexGeometry.TOP05.MargolisLine
