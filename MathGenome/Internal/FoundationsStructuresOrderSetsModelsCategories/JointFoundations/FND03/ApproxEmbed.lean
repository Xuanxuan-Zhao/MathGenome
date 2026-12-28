import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ApproxEmbed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PseudoLimits
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuedInterpret
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial Filter IntermediateField ValuedSyntax Interpret.Atoms
open private prod_approx ratio_unit ratio_mul from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PseudoLimits
universe u v w i k t
variable {K : Type u} [Field K] {L : Type v} [Field L] {M : Type w} [Field M]
  {A : ValuationSubring K} {B : ValuationSubring L} {D : ValuationSubring M}
  {I : Type i} [LinearOrder I] [Nonempty I] [NoMaxOrder I]

private theorem near_iff {x a : L} (ha : a ≠ 0) :
    0 < value B (x / a - 1) ↔ value B a < value B (x - a) := by
  rw [div_sub_one ha, value_div, LinearOrderedAddCommGroupWithTop.sub_pos]
  simp [value_eq_top_iff, ha]

private theorem near_val {x a : L} (ha : a ≠ 0) (h : 0 < value B (x / a - 1)) :
    value B x = value B a := by
  calc
    _ = value B (x / a * a) := by rw [div_mul_cancel₀ _ ha]
    _ = _ := by rw [value_mul, ratio_unit h, zero_add]

private theorem near_ne {x a : L} (ha : a ≠ 0) (h : 0 < value B (x / a - 1)) :
    x ≠ 0 := by
  rw [Ne, ← value_eq_top_iff B, near_val ha h, value_eq_top_iff]
  exact ha

private theorem near_flip {x a : L} (ha : a ≠ 0) (h : 0 < value B (x / a - 1)) :
    0 < value B (a / x - 1) := by
  rw [near_iff (near_ne ha h), near_val ha h, ← neg_sub, value_neg]
  exact (near_iff ha).mp h

private theorem near_map {f : K →+* L} (h : IsValuedEmbedding A B f) (x a : K) :
    0 < value A (x / a - 1) ↔ 0 < value B (f x / f a - 1) := by
  rw [← value_one A, ← not_le, ← divides_iff_value_le, h, map_one,
    divides_iff_value_le, value_one, not_le, map_sub, map_one, map_div₀]

private theorem near_res {x a : L} (ha : a ≠ 0) (h : 0 < value B (x / a - 1)) :
    residue B x = residue B a := by
  by_cases e : value B a = 0
  · have ex := (near_val ha h).trans e
    apply (residue_eq_iff B ⟨x,(mem_iff_value_nonneg B _).mpr ex.ge⟩
      ⟨a,(mem_iff_value_nonneg B _).mpr e.ge⟩).mpr
    exact e.symm.trans_lt ((near_iff ha).mp h)
  · exact (not_ne_iff.mp (mt (residue_ne_zero_iff B x).mp
      (by rwa [near_val ha h]))).trans (not_ne_iff.mp (mt (residue_ne_zero_iff B a).mp e)).symm

private theorem near_ac {x a : L} (ha : a ≠ 0) (h : 0 < value B (x / a - 1))
    (ac : Angular B) : ac.val x = ac.val a := by
  have hv := ratio_unit h
  let u : B := ⟨x/a,(mem_iff_value_nonneg B _).mpr hv.ge⟩
  have hu := (isUnit_iff_value_zero B u).mpr hv
  have he : ac.val (x/a) = 1 := by
    calc
      _ = ac.val (hu.unit : L) := rfl
      _ = _ := ac.property.2.1 _
      _ = residue B (x/a) := (residue_integral B u).symm
      _ = residue B 1 := (residue_eq_iff B u 1).mpr h
      _ = 1 := (residue_arithmetic B).2.1
  conv_lhs => rw [← div_mul_cancel₀ x ha, ac.property.1 _ _ (div_ne_zero (near_ne ha h) ha) ha, he, one_mul]

variable [Algebra K L] [Algebra K M]

private theorem poly_term (p : K[X]) (D : ValuationSubring M) :
    letI := divStructure D
    ∃ t : T (K ⊕ Fin 1), ∀ y : Fin 1 → M,
      t.realize (Sum.elim (algebraMap K M) y) = aeval (y 0) p := by
  let := divStructure D
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨.var (.inl a), fun y => ?_⟩
    rw [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨add s t, fun y => ?_⟩
    rw [map_add, ← hs, ← ht]
    rfl
  | monomial n a ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨mul s (.var (.inr 0)), fun y => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← hs]
    rfl

omit [NoMaxOrder I] in
private theorem sat_poly {κ : Cardinal.{k}} (hk : HasCardinalLT K κ)
    (c : I → K) (D : ValuationSubring M) :
    letI := divStructure D
    IsSaturated divLanguage M κ →
    ∃ y : M, ∀ (p : K[X]) (a : K), a ≠ 0 →
      (∀ᶠ j in atTop, 0 < value D (algebraMap K M (p.eval (c j)) / algebraMap K M a - 1)) →
      0 < value D (aeval y p / algebraMap K M a - 1) := by
  let := divStructure D
  intro hs
  obtain ⟨y,hy⟩ := Interpret.tupleLimit hs (algebraMap K M) hk (Ultrafilter.of (atTop : Filter I))
    (fun j (_ : Fin 1) => algebraMap K M (c j))
  refine ⟨y 0, fun p a ha he => ?_⟩
  obtain ⟨s,hs'⟩ := poly_term p D
  let t : T (K ⊕ Fin 1) := .var (.inl a)
  let q := (dv (add s (neg t)) t).not
  have hq (z : Fin 1 → M) : q.Realize (Sum.elim (algebraMap K M) z) ↔
      0 < value D (aeval (z 0) p / algebraMap K M a - 1) := by
    rw [near_iff ((map_ne_zero_iff (algebraMap K M) (algebraMap K M).injective).mpr ha),
      FirstOrder.Language.Formula.realize_not, dv_iff, not_le, ← hs', sub_eq_add_neg]
    rfl
  apply (hq y).mp
  apply (hy q).mpr
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [he] with j hj
  apply (hq _).mpr
  rw [aeval_algebraMap_apply_eq_algebraMap_eval]
  exact hj

omit [Nonempty I] in
private theorem source_estimate [IsAlgClosed L] {c : I → K}
    {γ : I → WithTop (Gamma B)} {x : L}
    (hc : PseudoConvergent B (algebraMap K L ∘ c) γ)
    (hx : PseudoLimit B (algebraMap K L ∘ c) γ x)
    (hn : ∀ a : L, IsAlgebraic K a → ¬ PseudoLimit B (algebraMap K L ∘ c) γ a)
    (p : K[X]) (hp : p ≠ 0) :
    ∀ᶠ j in atTop, p.eval (c j) ≠ 0 ∧
      0 < value B (aeval x p / algebraMap K L (p.eval (c j)) - 1) := by
  let q := p.map (algebraMap K L)
  have hq : q ≠ 0 := by simp [q,hp]
  have he (z : L) : aeval z p = q.leadingCoeff * (q.roots.map (z - ·)).prod :=
    (eval_map_algebraMap _ _).symm.trans ((IsAlgClosed.splits q).eval_eq_prod_roots _)
  have hr : ∀ a ∈ q.roots, ¬ PseudoLimit B (algebraMap K L ∘ c) γ a := by
    intro a ha
    apply hn a
    exact ⟨p,hp,by rw [← eval_map_algebraMap]; exact (mem_roots hq).mp ha⟩
  filter_upwards [prod_approx hc hx q.roots hr] with j hj
  have hl := leadingCoeff_ne_zero.mpr hq
  have eq := he (algebraMap K L (c j))
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at eq
  constructor
  · intro e
    rw [e,map_zero] at eq
    exact mul_ne_zero hl hj.1 eq.symm
  · rw [eq,he,mul_div_mul_left _ _ hl]
    exact hj.2

private theorem simple_repr (x : L) (z : K⟮x⟯) :
    ∃ p q : K[X], z = aeval (AdjoinSimple.gen K x) p / aeval (AdjoinSimple.gen K x) q := by
  obtain ⟨p,q,h⟩ := (mem_adjoin_simple_iff K _).mp z.property
  refine ⟨p,q,Subtype.ext ?_⟩
  change K⟮x⟯.val z = K⟮x⟯.val (_ / _)
  rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply]
  exact h

theorem simple_transcendental_lift {x : L} {y : M}
    (hx : Transcendental K x) (hy : Transcendental K y) :
    ∃ f : K⟮x⟯ →ₐ[K] M, f (AdjoinSimple.gen K x) = y := by
  let E := K⟮x⟯
  let g : K[X] →ₐ[K] E := aeval (AdjoinSimple.gen K x)
  let : Algebra K[X] E := g.toRingHom.toAlgebra
  have : FaithfulSMul K[X] E := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    intro p q h
    apply (transcendental_iff_injective.mp hx)
    change g p = g q at h
    have e := congrArg E.val h
    unfold g at e
    rw [← aeval_algHom_apply, ← aeval_algHom_apply] at e
    exact e
  have : IsFractionRing K[X] E := IsFractionRing.of_field K[X] E (simple_repr (K := K) x)
  have hi : Function.Injective (aeval y : K[X] →ₐ[K] M).toRingHom :=
    transcendental_iff_injective.mp hy
  let f : E →+* M := IsFractionRing.lift hi
  have hf (p : K[X]) : f (aeval (AdjoinSimple.gen K x) p) = aeval y p :=
    IsFractionRing.lift_algebraMap (K := E) hi p
  have hc (a : K) : f (algebraMap K E a) = algebraMap K M a := by
    simpa only [aeval_C] using hf (Polynomial.C a)
  refine ⟨{ f with commutes' := hc }, ?_⟩
  change f _ = _
  simpa only [aeval_X] using hf X

private theorem near_div {x y a b : L} (hb : b ≠ 0)
    (h : 0 < value B (x / a - 1)) (k : 0 < value B (y / b - 1)) :
    0 < value B (x / y / (a / b) - 1) := by
  have e := ratio_mul h (near_flip hb k)
  rwa [div_div_div_comm, div_eq_mul_inv (x/a), inv_div, ← mul_div_mul_comm]

private theorem near_pair {x a b : L} (ha : a ≠ 0)
    (h : 0 < value B (x / a - 1)) (k : 0 < value B (x / b - 1)) :
    0 < value B (a / b - 1) := by
  have e := near_div ha k h
  rwa [div_self (near_ne ha h), one_div, inv_div] at e

omit [NoMaxOrder I] in
private theorem common_approx {x : L} {y : M} {c : I → K}
    (f : K⟮x⟯ →ₐ[K] M) (hf : f (AdjoinSimple.gen K x) = y)
    (hp : ∀ p : K[X], p ≠ 0 → ∀ᶠ j in atTop, p.eval (c j) ≠ 0 ∧
        0 < value B (aeval x p / algebraMap K L (p.eval (c j)) - 1) ∧
        0 < value D (aeval y p / algebraMap K M (p.eval (c j)) - 1))
    (z : K⟮x⟯) (hz : z ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ 0 < value B ((z : L) / algebraMap K L a - 1) ∧
      0 < value D (f z / algebraMap K M a - 1) := by
  obtain ⟨p,q,rfl⟩ := simple_repr x z
  have h1 : p ≠ 0 := by rintro rfl; simp at hz
  have h2 : q ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨j,⟨ha,hx,hy⟩,hb,hx',hy'⟩ := ((hp p h1).and (hp q h2)).exists
  refine ⟨_,div_ne_zero ha hb,?_,?_⟩
  · change 0 < value B (K⟮x⟯.val (_ / _) / _ - 1)
    rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, map_div₀]
    exact near_div ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hb) hx hx'
  · rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hf, map_div₀]
    exact near_div ((map_ne_zero_iff _ (algebraMap K M).injective).mpr hb) hy hy'

theorem approxEmbed : Laws.approxEmbed.{u,v,w,i,k,t} := by
  intro K _ L _ _ _ M _ _ A B D hB hD I _ _ _ c γ x hc hx hn κ hk
  let := divStructure D
  intro hs
  have ht : Transcendental K x := fun h => hn x h hx
  obtain ⟨y,hy⟩ := sat_poly hk c D hs
  have hp : ∀ p : K[X], p ≠ 0 → ∀ᶠ j in atTop, p.eval (c j) ≠ 0 ∧
        0 < value B (aeval x p / algebraMap K L (p.eval (c j)) - 1) ∧
        0 < value D (aeval y p / algebraMap K M (p.eval (c j)) - 1) := by
    intro p h
    have he := source_estimate hc hx hn p h
    filter_upwards [he] with j hj
    refine ⟨hj.1,hj.2,hy p _ hj.1 ?_⟩
    filter_upwards [he] with l hl
    apply (near_map hD _ _).mp
    apply (near_map hB _ _).mpr
    exact near_pair ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hl.1) hl.2 hj.2
  have ht' : Transcendental K y := by
    rintro ⟨p,h,he⟩
    obtain ⟨j,hj,_,hr⟩ := (hp p h).exists
    exact near_ne ((map_ne_zero_iff _ (algebraMap K M).injective).mpr hj) hr he
  obtain ⟨f,hf⟩ := simple_transcendental_lift ht ht'
  let E := K⟮x⟯
  let V := B.comap E.val.toRingHom
  have hv : IsValuedEmbedding V B E.val.toRingHom := extends_iff_comap.mpr rfl
  have H : ∀ z : E, ∃ a : K,
      value B z = value B (algebraMap K L a) ∧ value D (f z) = value D (algebraMap K M a) ∧
      residue B z = residue B (algebraMap K L a) ∧ residue D (f z) = residue D (algebraMap K M a) := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0,by simp [hz]⟩
    obtain ⟨a,ha,h1,h2⟩ := common_approx f hf hp z hz
    have hL := (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha
    have hM := (map_ne_zero_iff _ (algebraMap K M).injective).mpr ha
    exact ⟨a,near_val hL h1,near_val hM h2,near_res hL h1,near_res hM h2⟩
  refine ⟨ht,y,ht',hp,f,hf,?_,H,?_⟩
  · intro z w
    obtain ⟨a,ha,ha',_⟩ := H z
    obtain ⟨b,hb,hb',_⟩ := H w
    rw [hv]
    change Divides B (z : L) (w : L) ↔ Divides D (f z) (f w)
    rw [divides_iff_value_le, divides_iff_value_le, ha,hb,ha',hb',
      ← divides_iff_value_le, ← divides_iff_value_le, ← hB, ← hD]
  · intro F _ W g hg ac bc r hr z
    by_cases hz : z = 0
    · simpa [hz] using hr 0
    obtain ⟨a,ha,h1,h2⟩ := common_approx f hf hp z hz
    have h3 := (near_map hg z (algebraMap K E a)).mp
      ((near_map hv z (algebraMap K E a)).mpr h1)
    rw [near_ac ((map_ne_zero_iff g g.injective).mpr
      ((map_ne_zero_iff _ (algebraMap K E).injective).mpr ha)) h3 ac,
      near_ac ((map_ne_zero_iff _ (algebraMap K M).injective).mpr ha) h2 bc]
    exact hr a

end JointFoundations.FND03.Valued
