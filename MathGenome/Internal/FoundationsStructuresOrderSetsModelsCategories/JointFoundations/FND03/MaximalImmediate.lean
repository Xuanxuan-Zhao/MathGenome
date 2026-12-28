import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MaximalImmediate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PseudoLimits
import Mathlib.Order.Zorn
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial Filter IntermediateField
universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L}

private theorem transport_lt {f : K →+* L} (h : IsValuedEmbedding A B f) (x y : K) :
    value B (f x) < value B (f y) ↔ value A x < value A y := by
  rw [← not_le, ← not_le (a := value A y), ← divides_iff_value_le,
    ← divides_iff_value_le, h]

private theorem transport_eq {f : K →+* L} (h : IsValuedEmbedding A B f) (x y : K) :
    value B (f x) = value B (f y) ↔ value A x = value A y := by
  simp only [le_antisymm_iff, ← divides_iff_value_le, h x y, h y x]

-- Express immediacy in the ambient field so the witnesses survive unions.
private theorem immediate_criterion [Algebra K L] (h : IsValuedEmbedding A B (algebraMap K L))
    (H : IntermediateField K L) :
    ImmediateIntermediate A B H ↔ ∀ x ∈ H, x ≠ (0 : L) →
      ∃ a : K, value B x < value B (x - algebraMap K L a) := by
  let D := B.comap H.val.toRingHom
  have k : IsValuedEmbedding D B H.val.toRingHom := extends_iff_comap.mpr rfl
  constructor
  · rintro ⟨e,hi⟩ x hx hn
    obtain ⟨a,ha⟩ := immediate_improve e hi ⟨x,hx⟩ (fun t => hn (congrArg H.val t))
    have ht := (transport_lt k _ _).mpr ha
    rw [map_sub] at ht
    exact ⟨a,ht⟩
  · intro hp
    have e : IsValuedEmbedding A D (algebraMap K H) := by
      apply extends_iff_comap.mpr
      unfold D
      rw [ValuationSubring.comap_comap]
      exact extends_iff_comap.mp h
    refine ⟨e, immediate_of_ratio e ?_⟩
    intro x hx
    obtain ⟨a,ha⟩ := hp x x.property (fun t => hx (Subtype.ext t))
    have ht : value D x < value D (x - algebraMap K H a) := by
      rw [← transport_lt k, map_sub]
      exact ha
    have he : value D (algebraMap K H a) = value D x := by
      simpa using (value_sub_eq_min D x (x - algebraMap K H a) ht.ne).trans
        (min_eq_left ht.le)
    have hn : algebraMap K H a ≠ 0 := by
      intro t
      rw [t,sub_zero] at ht
      exact ht.false
    refine ⟨a, fun t => hn (by rw [t,map_zero]), ?_⟩
    rw [div_sub_one hn, value_div, he, LinearOrderedAddCommGroupWithTop.sub_pos]
    exact Or.inl ht

theorem maximal_immediate :
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosure K L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    ∃ H : IntermediateField K L, Maximal (ImmediateIntermediate A B) H := by
  intro K _ L _ _ _ A B h
  have hb : ImmediateIntermediate A B ⊥ := by
    apply (immediate_criterion h _).mpr
    intro x hx hn
    obtain ⟨a,rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨a, by rw [sub_self,value_zero]; exact lt_top_iff_ne_top.mpr (mt (value_eq_top_iff B _).mp hn)⟩
  suffices ∃ H, ⊥ ≤ H ∧ Maximal (ImmediateIntermediate A B) H by
    obtain ⟨H,_,hm⟩ := this
    exact ⟨H,hm⟩
  apply zorn_le_nonempty₀ {H | ImmediateIntermediate A B H} _ ⊥ hb
  intro c hc ch y hy
  let U : IntermediateField K L := {
    carrier := {x | ∃ H ∈ c, x ∈ H}
    algebraMap_mem' := fun a => ⟨y,hy,y.algebraMap_mem a⟩
    zero_mem' := ⟨y,hy,y.zero_mem⟩
    one_mem' := ⟨y,hy,y.one_mem⟩
    inv_mem' := by rintro x ⟨H,hH,hx⟩; exact ⟨H,hH,H.inv_mem hx⟩
    add_mem' := by
      rintro x z ⟨F,hF,hx⟩ ⟨G,hG,hz⟩
      obtain ⟨H,hH,f,g⟩ := ch.directedOn F hF G hG
      exact ⟨H,hH,H.add_mem (f hx) (g hz)⟩
    mul_mem' := by
      rintro x z ⟨F,hF,hx⟩ ⟨G,hG,hz⟩
      obtain ⟨H,hH,f,g⟩ := ch.directedOn F hF G hG
      exact ⟨H,hH,H.mul_mem (f hx) (g hz)⟩ }
  refine ⟨U,(immediate_criterion h U).mpr ?_,fun H hH x hx => ⟨H,hH,hx⟩⟩
  rintro x ⟨H,hH,hx⟩
  exact (immediate_criterion h H).mp (hc hH) x hx

-- If every root separates from the family, each linear factor has eventually
-- constant value. The leading coefficient is constant even for nonmonic p.
private theorem increasing_eval_limit [IsAlgClosed L]
    {I : Type w} [LinearOrder I] [Nonempty I] [NoMaxOrder I]
    {c : I → L} (p : L[X]) (hc : PseudoConvergent B c (fun i => value B (p.eval (c i)))) :
    ∃ z, PseudoLimit B c (fun i => value B (p.eval (c i))) z := by
  by_contra! hn
  have stable (s : Multiset L) :
      ∃ δ, ∀ᶠ i in atTop, value B (s.map (c i - ·)).prod = δ := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @cons a s ih =>
      obtain ⟨d,hd⟩ := pseudo_separation hc a (hn a)
      obtain ⟨e,he⟩ := ih
      refine ⟨d+e,?_⟩
      filter_upwards [hd,he] with i hi hi'
      rw [Multiset.map_cons,Multiset.prod_cons,value_mul,hi',← neg_sub,value_neg,hi.1]
  obtain ⟨δ,hδ⟩ := stable p.roots
  obtain ⟨i,hi⟩ := hδ.exists
  obtain ⟨j,hj,hij⟩ := (hδ.and (eventually_gt_atTop i)).exists
  apply (hc.1 hij).ne
  dsimp only
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots,(IsAlgClosed.splits p).eval_eq_prod_roots,
    value_mul,value_mul,hi,hj]

private theorem residue_isometry (p : Polynomial A) (x y : A)
    (he : IsLocalRing.residue A x = IsLocalRing.residue A y)
    (hd : IsLocalRing.residue A (p.derivative.eval y) ≠ 0) :
    value A ((↑(p.eval x) : K) - ↑(p.eval y)) = value A ((x : K) - y) := by
  obtain ⟨c,hc⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add y (x-y)
  rw [add_sub_cancel] at hc
  have hu : IsUnit (c * (x-y) + p.derivative.eval y) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    simpa [he] using hd
  have e : p.eval x - p.eval y = (c * (x-y) + p.derivative.eval y) * (x-y) := by
    rw [← hc]
    ring
  change value A (A.subtype (p.eval x) - A.subtype (p.eval y)) = _
  rw [← map_sub,e,map_mul,value_mul]
  exact (congrArg (· + value A ((x : K) - y)) ((isUnit_iff_value_zero A _).mp hu)).trans (zero_add _)

private theorem newton_improve (p : Polynomial A) (x : A)
    (hz : IsLocalRing.residue A (p.eval x) = 0)
    (hd : IsLocalRing.residue A (p.derivative.eval x) ≠ 0)
    (hn : p.eval x ≠ 0) :
    ∃ y : A, IsLocalRing.residue A y = IsLocalRing.residue A x ∧
      value A ↑(p.eval x) < value A ↑(p.eval y) := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hd)
  refine ⟨x + -(u * p.eval x),by simp [hz],?_⟩
  obtain ⟨c,hc⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add x (-(u * p.eval x))
  have e : p.eval (x + -(u * p.eval x)) = (c * u ^ 2 * p.eval x) * p.eval x := by
    rw [← hc,mul_neg,← mul_assoc (p.derivative.eval x),hu]
    ring
  have hp : 0 < value A (c * u ^ 2 * p.eval x : A) := by
    rw [← mem_maximalIdeal_iff_value_pos, ← IsLocalRing.residue_eq_zero_iff]
    simp [hz]
  have ht : value A ↑(p.eval x) ≠ ⊤ := by
    rw [ne_eq,value_eq_top_iff]
    exact fun he => hn (Subtype.ext he)
  rw [e]
  change _ < value A ((↑(c * u ^ 2 * p.eval x) : K) * ↑(p.eval x))
  rw [value_mul]
  simpa using (add_lt_add_iff_left_of_ne_top ht).mpr hp

private theorem henselian_of_pseudo [Algebra K L] [IsAlgClosed L]
    (h : IsValuedEmbedding A B (algebraMap K L))
    (closed : ∀ (I : Type v) [LinearOrder I] [Nonempty I] [NoMaxOrder I]
      (c : I → K) (γ : I → WithTop (Gamma B)),
      PseudoConvergent B (algebraMap K L ∘ c) γ →
      (∃ z, PseudoLimit B (algebraMap K L ∘ c) γ z) →
      ∃ a, PseudoLimit B (algebraMap K L ∘ c) γ (algebraMap K L a)) :
    Henselian A := by
  classical
  intro p a ha hd
  by_contra! hn
  let R := {x : A // IsLocalRing.residue A x = a}
  let f := algebraMap K L
  let g := f.comp A.subtype
  let q := p.map g
  let V : R → WithTop (Gamma B) := fun x => value B (g (p.eval x.val))
  have hz (x : R) : IsLocalRing.residue A (p.eval x.val) = 0 := by
    rw [← eval_map_apply,x.property,ha]
  have hu (x : R) : IsLocalRing.residue A (p.derivative.eval x.val) ≠ 0 := by
    rw [← eval_map_apply,← derivative_map,x.property]
    exact hd
  have improve (x : R) : ∃ y : R, V x < V y := by
    obtain ⟨y,hy,ht⟩ := newton_improve p x.val (hz x) (hu x) (hn x.val x.property)
    exact ⟨⟨y,hy.trans x.property⟩,(transport_lt h _ _).mpr ht⟩
  -- The pseudo-limit theorem works for any linear order without a maximum,
  -- so we may index by all attained values and choose a lift for each.
  let I := Set.range V
  obtain ⟨b,hb⟩ := IsLocalRing.residue_surjective a
  let r : R := ⟨b,hb⟩
  have : Nonempty I := ⟨⟨V r,r,rfl⟩⟩
  have : NoMaxOrder I := by
    constructor
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy⟩ := improve x
    exact ⟨⟨_,y,rfl⟩,hy⟩
  have pick (i : I) : ∃ x : R, V x = i.val := i.property
  choose d hd' using pick
  let c : I → K := fun i => (d i).val
  let γ := V ∘ d
  have iso (x y : R) : value B (g x.val - g y.val) =
      value B (g (p.eval x.val) - g (p.eval y.val)) := by
    rw [← map_sub,← map_sub]
    exact (transport_eq h _ _).mpr (residue_isometry p x.val y.val
      (x.property.trans y.property.symm) (hu y)).symm
  have mono : StrictMono γ := by
    intro i j hij
    change V (d i) < V (d j)
    rw [hd',hd']
    exact hij
  have pc : PseudoConvergent B (f ∘ c) γ := by
    refine ⟨mono,?_⟩
    intro i j hij
    change value B (g (d j).val - g (d i).val) = γ i
    rw [iso, value_sub_eq_min B _ _ (mono hij).ne']
    exact min_eq_right (mono hij).le
  have eqv : γ = fun i => value B (q.eval ((f ∘ c) i)) := by
    funext i
    change _ = value B ((p.map g).eval (g (d i).val))
    rw [eval_map_apply]
    rfl
  have ex : ∃ z, PseudoLimit B (f ∘ c) γ z := by
    rw [eqv] at pc ⊢
    exact increasing_eval_limit q pc
  obtain ⟨x,hx⟩ := closed I c γ pc ex
  let i₀ : I := ⟨V r,r,rfl⟩
  have near : 0 < value A (x - c i₀) := by
    have e : value A (x - c i₀) = value A ↑(p.eval (d i₀).val) := by
      rw [← transport_eq h,map_sub]
      exact hx i₀
    rw [e,← mem_maximalIdeal_iff_value_pos,← IsLocalRing.residue_eq_zero_iff]
    exact hz _
  have xm : x ∈ A := by
    exact sub_add_cancel x (c i₀) ▸ add_mem
      ((mem_iff_value_nonneg A _).mpr near.le) (d i₀).val.property
  let t : A := ⟨x,xm⟩
  have ht : IsLocalRing.residue A t = a := by
    have e := (residue_eq_iff A t (d i₀).val).mpr near
    rw [residue_integral,residue_integral] at e
    exact e.trans (d i₀).property
  let s : R := ⟨t,ht⟩
  obtain ⟨y,hy⟩ := improve s
  let j : I := ⟨V y,y,rfl⟩
  have lt : V s < V (d j) := by rw [hd']; exact hy
  have e : value B (g s.val - g (d j).val) = V (d j) := hx j
  rw [iso,value_sub_eq_min B _ _ lt.ne] at e
  exact lt.ne ((min_eq_left lt.le).symm.trans e)

theorem maximal_immediate_henselian :
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosure K L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    ∀ H : IntermediateField K L, Maximal (ImmediateIntermediate A B) H →
      Henselian (B.comap H.val.toRingHom) := by
  intro K _ L _ _ _ A B h H hm
  let D := B.comap H.val.toRingHom
  have k : IsValuedEmbedding D B (algebraMap H L) := extends_iff_comap.mpr rfl
  have : Algebra.IsAlgebraic H L := Algebra.IsAlgebraic.tower_top (K := K) H
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  apply henselian_of_pseudo k
  intro I _ _ _ c γ pc ex
  by_contra! hn
  obtain ⟨x,hx⟩ := ex
  obtain ⟨z,_,hz,_,_,_,_,e,hi⟩ := algebraic_pseudo_limit k c γ pc hn
    ⟨x, Algebra.IsAlgebraic.isAlgebraic x,hx⟩
  -- Compose the two immediate embeddings and view the result over K.
  let F := H⟮z⟯
  let G := F.restrictScalars K
  have sub : H ≤ G := fun x hx => F.algebraMap_mem (⟨x,hx⟩ : H)
  obtain ⟨l,hl⟩ := hm.1
  have im : ImmediateIntermediate A B G := by
    refine ⟨embedding_comp l e,?_⟩
    change Immediate (embedding_comp l e)
    obtain ⟨hv,hr⟩ := side_comp l e (embedding_comp l e)
    constructor
    · rw [hv]
      exact hi.1.comp hl.1
    · rw [hr]
      exact hi.2.comp hl.2
  have mem : z ∈ H := hm.2 im sub (mem_adjoin_simple_self H z)
  exact hn ⟨z,mem⟩ hz

end JointFoundations.FND03.Valued
