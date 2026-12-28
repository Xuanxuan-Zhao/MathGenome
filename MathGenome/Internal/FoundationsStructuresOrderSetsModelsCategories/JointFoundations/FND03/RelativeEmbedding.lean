import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateGenerator
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImmediateRational
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DiagramEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.EmbedCore
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImmediateGenerator
noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial Filter IntermediateField ValuedSyntax Sorted ValuedSyntax.VFSort Cardinal
open private source_estimate near_val simple_repr from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ApproxEmbed
open private transport_lt transport_eq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private immediateFactors immediateComposite from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower
open private degree_one from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImmediateRational
universe u v w t
set_option maxHeartbeats 1000000
namespace RelLift
variable {K D : Type v} [Field K] [Field D] {L : Type w} [Field L]
  {A : ValuationSubring K} {B : ValuationSubring D} {V : ValuationSubring L}
  {κ : Cardinal.{t}}

private abbrev vars (K : Type v) := Sorted.extend (fun _ : K => field) field
private abbrev T (K : Type v) :=
  Term (signature false) (context (L := signature false) (vars K) []) field
private def constTerm (a : K) : T K :=
  Term.var (L := signature false) (τ := context (L := signature false) (vars K) []) (Sum.inl (some a))
private def polyEval [Algebra K L] (V : ValuationSubring L) (y : L) (s : T K) : L :=
  let b : Assignment (threeSorted V) (fun _ : K => field) := algebraMap K L
  Sorted.eval (threeSorted V) (env (threeSorted V)
    (push (threeSorted V) (s := field)
      b y) (Γ := []) (fun j => Fin.elim0 j)) s

private lemma polyTerm [Algebra K L] (V : ValuationSubring L) (p : K[X]) :
    ∃ s : T K, ∀ y : L, polyEval V y s = aeval y p := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨constTerm a, fun y => ?_⟩
    rw [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨r,hr⟩ := hq
    refine ⟨.app (Func.vf .add) ![s,r], fun y => ?_⟩
    rw [map_add, ← hs, ← hr]
    rfl
  | monomial n a ih =>
    obtain ⟨s,hs⟩ := ih
    let x : T K := Term.var (L := signature false) (τ := context (L := signature false) (vars K) []) (Sum.inl none)
    refine ⟨.app (Func.vf .mul) ![s,x], fun y => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← hs]
    rfl

private lemma realize [Algebra K L] (hk : HasCardinalLT K κ)
    (hs : Saturated (threeSorted V) κ) {I : Type v} [LinearOrder I] [Nonempty I]
    (c : I → K) :
    ∃ y : L, ∀ (p : K[X]) (a : K),
      (∀ᶠ j in atTop, value V (algebraMap K L (p.eval (c j))) = value V (algebraMap K L a)) →
      value V (aeval y p) = value V (algebraMap K L a) := by
  let b : Assignment (threeSorted V) (fun _ : K => field) := algebraMap K L
  obtain ⟨y,hy⟩ := sortedLimitVars hs b hk (Ultrafilter.of (atTop : Filter I))
    (s := field) (fun j => algebraMap K L (c j))
  let z : L := y
  refine ⟨z,fun p a h => ?_⟩
  obtain ⟨s,he⟩ := polyTerm (K := K) V p
  let q : Formula (signature false) (vars K) :=
    .eq (.app Func.val (fun _ => s)) (.app Func.val (fun _ => constTerm a))
  rw [← he]
  apply (hy q).mpr
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [h] with j hj
  change value V (polyEval V (algebraMap K L (c j)) s) = _
  rwa [he, aeval_algebraMap_apply_eq_algebraMap_eval]

section
variable [Algebra K D] [Algebra K L]

private lemma rational (h : IsValuedEmbedding A B (algebraMap K D))
    (hi : Immediate h) (ht : Tame A) (k : IsValuedEmbedding A V (algebraMap K L))
    (hk : HasCardinalLT K κ) (hs : Saturated (threeSorted V) κ)
    (x : D) (hx : Transcendental K x) :
    ∃ f : K⟮x⟯ →ₐ[K] L, IsValuedEmbedding (B.comap (algebraMap K⟮x⟯ D)) V f.toRingHom := by
  have out : x ∉ Set.range (algebraMap K D) := by
    rintro ⟨a,rfl⟩
    exact hx (isAlgebraic_algebraMap a)
  obtain ⟨I,lo,ne,_,nm,c,_,hc,cof⟩ := (immediate_approx h hi x out).2
  let P := AlgebraicClosure D
  let j := IsScalarTower.toAlgHom K D P
  obtain ⟨W,hw⟩ := exists_extension B j.toRingHom
  have hj : IsValuedEmbedding B W j.toRingHom := hw
  have hjK : IsValuedEmbedding A W (algebraMap K P) :=
    embedding_comp h hj
  let γ := fun i => value W (j x - algebraMap K P (c i))
  have cmp (a b : K) : value W (j x - algebraMap K P a) < value W (j x - algebraMap K P b) ↔
      value B (x - algebraMap K D a) < value B (x - algebraMap K D b) := by
    rw [← j.commutes, ← j.commutes b, ← map_sub, ← map_sub]
    exact transport_lt hj _ _
  have pc : PseudoConvergent W (algebraMap K P ∘ c) γ := by
    refine ⟨fun i l il => (cmp _ _).mpr (hc.1 il), ?_⟩
    intro i l il
    simp only [Function.comp_apply,γ,← j.commutes,← map_sub]
    exact (transport_eq hj _ _).mpr (by rw [map_sub]; exact hc.2 i l il)
  have avoid (a : K) : ¬ PseudoLimit W (algebraMap K P ∘ c) γ (algebraMap K P a) := by
    intro ha
    obtain ⟨i,lt⟩ := cof a
    have l := (cmp _ _).mpr lt
    have e := value_sub_eq_min W (j x - algebraMap K P (c i)) (j x - algebraMap K P a) l.ne'
    rw [sub_sub_sub_cancel_left, min_eq_right l.le] at e
    exact l.ne (e.symm.trans (ha i))
  have hn := noAlgebraicPseudoLimit (tame_defectless ht) hjK c γ pc avoid
  obtain ⟨y,hy⟩ := realize hk hs c
  have matchVal (p : K[X]) : ∃ a : K, value B (aeval x p) = value B (algebraMap K D a) ∧
      value V (aeval y p) = value V (algebraMap K L a) := by
    by_cases hp : p = 0
    · exact ⟨0,by simp [hp]⟩
    have ev : ∀ᶠ i in atTop, value B (aeval x p) = value B (algebraMap K D (p.eval (c i))) := by
      have lim : PseudoLimit W (algebraMap K P ∘ c) γ (j x) := fun _ => rfl
      filter_upwards [source_estimate pc lim hn p hp] with i hi
      apply (transport_eq hj _ _).mp
      change value W (j _) = value W (j _)
      rw [← aeval_algHom_apply, j.commutes]
      exact near_val ((_root_.map_ne_zero (algebraMap K P)).mpr hi.1) hi.2
    obtain ⟨i,ei⟩ := ev.exists
    refine ⟨_,ei,hy p _ ?_⟩
    filter_upwards [ev] with l el
    exact (transport_eq k _ _).mpr ((transport_eq h _ _).mp (el.symm.trans ei))
  have ty : Transcendental K y := by
    rintro ⟨p,hp,he⟩
    obtain ⟨a,ea,eb⟩ := matchVal p
    rw [he,value_zero,eq_comm,value_eq_top_iff,map_eq_zero] at eb
    rw [eb,map_zero,value_zero,value_eq_top_iff] at ea
    exact hx ⟨p,hp,ea⟩
  obtain ⟨f,hf⟩ := simple_transcendental_lift hx ty
  have aux (z : K⟮x⟯) : ∃ a : K, value B z = value B (algebraMap K D a) ∧
      value V (f z) = value V (algebraMap K L a) := by
    obtain ⟨p,q,rfl⟩ := simple_repr x z
    obtain ⟨a,ha,ha'⟩ := matchVal p
    obtain ⟨b,hb,hb'⟩ := matchVal q
    refine ⟨a/b,?_,?_⟩
    · change value B (K⟮x⟯.val (aeval (AdjoinSimple.gen K x) p / aeval (AdjoinSimple.gen K x) q)) = _
      rw [map_div₀,map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,value_div,value_div]
      exact congrArg₂ (· - ·) ha hb
    · rw [map_div₀,map_div₀,← aeval_algHom_apply,← aeval_algHom_apply,hf,value_div,value_div,ha',hb']
  refine ⟨f,?_⟩
  have incl : IsValuedEmbedding (B.comap (algebraMap K⟮x⟯ D)) B (algebraMap K⟮x⟯ D) :=
    extends_iff_comap.mpr rfl
  intro z w
  obtain ⟨a,ha,ha'⟩ := aux z
  obtain ⟨b,hb,hb'⟩ := aux w
  rw [incl]
  change Divides B (z : D) (w : D) ↔ Divides V (f z) (f w)
  rw [divides_iff_value_le,divides_iff_value_le,ha,hb,ha',hb',
    ← divides_iff_value_le,← divides_iff_value_le,← h,← k]

end

open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private near_iff near_res from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ApproxEmbed

private lemma diagram [Algebra K D] (h : IsValuedEmbedding A B (algebraMap K D))
    (hi : Immediate h) {e : K →+* L} (hκ : ℵ₀ ≤ κ) (hd : HasCardinalLT D κ)
    (hs : Saturated (threeSorted V) κ)
    (loc : ∀ t : Finset D, let F := adjoin K (t : Set D)
      ∃ f : F →+* L, IsValuedEmbedding (B.comap F.val.toRingHom) V f ∧
        ∀ a : K, f (algebraMap K F a) = e a) :
    ∃ f : D →+* L, IsValuedEmbedding B V f ∧ ∀ a : K, f (algebraMap K D a) = e a := by
  classical
  have approx (x : D) : ∃ a : K, (x = 0 ∧ a = 0) ∨
      value B x < value B (x - algebraMap K D a) := by
    by_cases hx : x = 0
    · exact ⟨0,.inl ⟨hx,rfl⟩⟩
    obtain ⟨a,ha⟩ := immediate_improve h hi x hx
    exact ⟨a,.inr ha⟩
  choose a ha using approx
  let S := (⊥ : IntermediateField K D).toSubfield
  let b : S →+* L := e.comp (botEquiv K D).toAlgHom.toRingHom
  have eb (z : K) : b (algebraMap K (⊥ : IntermediateField K D) z) = e z :=
    congrArg e (botEquiv_def (E := D) z)
  suffices ∃ f : D →+* L, IsValuedEmbedding B V f ∧ (∀ z : S, f z = b z) ∧
      ∀ x, value V (f x) = value V (e (a x)) ∧ residue V (f x) = residue V (e (a x)) by
    obtain ⟨f,hf,ef,_⟩ := this
    exact ⟨f,hf,fun z => (ef (algebraMap K (⊥ : IntermediateField K D) z)).trans (eb z)⟩
  apply diagramEmbedding B V κ hκ hd hs S b (fun x => value V (e (a x)))
    (fun x => residue V (e (a x)))
  intro t
  let F := adjoin K (t : Set D)
  obtain ⟨f,hf,ef⟩ := loc t
  have inc : IsValuedEmbedding (B.comap F.val.toRingHom) B F.val.toRingHom :=
    extends_iff_comap.mpr rfl
  change ∃ f : F →+* L, (∀ x : F, ∀ z : S, (x : D) = z → f x = b z) ∧
    (∀ x y : F, Divides B x y ↔ Divides V (f x) (f y)) ∧
    ∀ x : F, value V (f x) = value V (e (a x)) ∧ residue V (f x) = residue V (e (a x))
  refine ⟨f,?_,fun x y => (inc x y).symm.trans (hf x y),?_⟩
  · intro x z eq
    obtain ⟨u,hu⟩ := mem_bot.mp (show (z : D) ∈ (⊥ : IntermediateField K D) from z.property)
    have ex : x = algebraMap K F u := Subtype.ext (eq.trans hu.symm)
    have ez : z = algebraMap K (⊥ : IntermediateField K D) u := Subtype.ext hu.symm
    rw [ex,ez,ef,eb]
  · intro x
    rcases ha x with ⟨hx,hz⟩ | lt
    · have ex : x = 0 := Subtype.ext hx
      change value V (f x) = value V (e (a x)) ∧ residue V (f x) = residue V (e (a x))
      rw [hz,ex,map_zero,map_zero]
      exact ⟨rfl,rfl⟩
    have hl : value V (f x) < value V (f x - e (a x)) := by
      rw [← ef,← map_sub]
      apply (transport_lt hf _ _).mpr
      apply (transport_lt inc _ _).mp
      rw [map_sub]
      exact lt
    have hn : f x ≠ 0 := fun eq => by rw [eq,value_zero] at hl; exact not_top_lt hl
    rw [← neg_sub,value_neg] at hl
    have hp := (near_iff hn).mpr hl
    exact ⟨(near_val hn hp).symm,(near_res hn hp).symm⟩

private lemma oneVariable (gen : Laws.immediateGenerator.{v}) [Algebra K D]
    (h : IsValuedEmbedding A B (algebraMap K D)) (hi : Immediate h) (ht : Tame A)
    (p : ℕ) (hp : p.Prime) (cp : CharP (Residue A) p)
    {e : K →+* L} (he : IsValuedEmbedding A V e) (hv : Henselian V)
    (hk : HasCardinalLT K κ) (hs : Saturated (threeSorted V) κ)
    (fg : ValuedFunctionField h) (td : Algebra.trdeg K D = 1) :
    ∃ f : D →+* L, IsValuedEmbedding B V f ∧ ∀ a : K, f (algebraMap K D a) = e a := by
  let P := AlgebraicClosure D
  obtain ⟨W,hw⟩ := exists_extension B (algebraMap D P)
  obtain ⟨M,hm,⟨j,ij⟩,_⟩ := henselization_exists.{v,v,v} hw
  let U := W.comap M.val.toRingHom
  obtain ⟨x,hx,gx⟩ := gen h ht p hp cp hi fg td hm.2
  have i : IsValuedEmbedding A U (algebraMap K M) := embedding_comp h j
  have ii : Immediate i := immediateComposite h j hi ij
  let := e.toAlgebra
  obtain ⟨f,hf⟩ := rational i ii ht (show IsValuedEmbedding A V (algebraMap K L) from he) hk hs x hx
  obtain ⟨g,⟨hg,eg⟩,_⟩ := IsHenselization.extend_unique gx hv hf
  refine ⟨g.comp (algebraMap D M),embedding_comp j hg,fun a => ?_⟩
  exact (DFunLike.congr_fun eg (algebraMap K K⟮x⟯ a)).trans (f.commutes a)

private lemma smallDegree (gen : Laws.immediateGenerator.{v}) [Algebra K D]
    (h : IsValuedEmbedding A B (algebraMap K D)) (hi : Immediate h) (ht : Tame A)
    (p : ℕ) (hp : p.Prime) (cp : CharP (Residue A) p)
    {e : K →+* L} (he : IsValuedEmbedding A V e) (hv : Henselian V)
    (hκ : ℵ₀ ≤ κ) (hd : HasCardinalLT D κ) (hs : Saturated (threeSorted V) κ)
    (td : Algebra.trdeg K D ≤ 1) :
    ∃ f : D →+* L, IsValuedEmbedding B V f ∧ ∀ a : K, f (algebraMap K D a) = e a := by
  apply diagram h hi hκ hd hs
  intro t
  let F := adjoin K (t : Set D)
  have inc : IsValuedEmbedding (B.comap F.val.toRingHom) B F.val.toRingHom :=
    extends_iff_comap.mpr rfl
  have j := restrict_extension h F
  have ij := (immediateFactors j inc hi).1
  by_cases hz : Algebra.trdeg K F = 0
  · have alg := trdeg_eq_zero_iff.mp hz
    have eq : F = ⊥ := by
      apply bot_unique
      intro x hx
      have ax : IsAlgebraic K x := (Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨x,hx⟩ : F)).algHom F.val
      have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional ax.isIntegral
      have ix : IsValuedEmbedding (B.comap K⟮x⟯.val.toRingHom) B K⟮x⟯.val.toRingHom :=
        extends_iff_comap.mpr rfl
      have jx := restrict_extension h K⟮x⟯
      have dx := degree_one (tame_defectless ht) jx (immediateFactors jx ix hi).1
      exact (finrank_eq_one_iff.mp dx) ▸ mem_adjoin_simple_self K x
    change ∃ f : F →+* L, IsValuedEmbedding (B.comap F.val.toRingHom) V f ∧
      ∀ a : K, f (algebraMap K F a) = e a
    rw [eq]
    refine ⟨e.comp (botEquiv K D).toAlgHom.toRingHom,?_,fun a => congrArg e (botEquiv_def a)⟩
    intro x y
    obtain ⟨a,rfl⟩ := (botEquiv K D).symm.surjective x
    obtain ⟨b,rfl⟩ := (botEquiv K D).symm.surjective y
    change _ ↔ Divides V (e ((botEquiv K D) _)) (e ((botEquiv K D) _))
    rw [AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
    exact ((restrict_extension h ⊥) a b).symm.trans (he a b)
  have tr := ((trdeg_le_of_injective F.val F.val.injective).trans td).antisymm
    (Cardinal.one_le_iff_pos.mpr (pos_of_ne_zero hz))
  have fg : ValuedFunctionField j := by
    have : Algebra.EssFiniteType K F := IntermediateField.essFiniteType_iff.mpr (fg_adjoin_finset t)
    exact IntermediateField.fg_top K F
  exact oneVariable gen j ij ht p hp cp he hv
    (hd.of_injective _ (algebraMap K D).injective) hs fg tr

private lemma degreeBound [Algebra K D] (x : D) :
    Algebra.trdeg K (algebraicClosure K⟮x⟯ D) ≤ 1 := by
  rw [← trdeg_add_eq K K⟮x⟯, trdeg_eq_zero (R := K⟮x⟯), add_zero]
  let z := AdjoinSimple.gen K x
  have htop : K⟮z⟯ = ⊤ := by
    apply IntermediateField.map_injective K⟮x⟯.val
    rw [IntermediateField.adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map,fieldRange_val]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin K ({z} : Set K⟮x⟯)) K⟮x⟯ := by
    constructor
    intro y
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    rw [htop]
    exact Algebra.IsAlgebraic.isAlgebraic _
  simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({z} : Set K⟮x⟯)

/-- Adjoining one more element and taking relative algebraic closure preserves
tameness and gives an immediate extension of transcendence degree at most one. -/
private lemma finiteStep (gen : Laws.immediateGenerator.{v}) (p : ℕ) [hp : Fact p.Prime]
    [CharP (Residue B) p] (ht : Tame B) (hv : Henselian V)
    (hκ : ℵ₀ ≤ κ) (hd : HasCardinalLT D κ) (hs : Saturated (threeSorted V) κ)
    (s : Finset D) :
    ∀ {K : Type v} [Field K] [Algebra K D] {A : ValuationSubring K}
      (h : IsValuedEmbedding A B (algebraMap K D)), Immediate h → Tame A →
      ∀ {e : K →+* L}, IsValuedEmbedding A V e →
        ∃ F : IntermediateField K D, (s : Set D) ⊆ F ∧
          ∃ f : F →+* L, IsValuedEmbedding (B.comap F.val.toRingHom) V f ∧
            ∀ a : K, f (algebraMap K F a) = e a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro K _ _ A h _ _ e he
    refine ⟨⊥,by simp,e.comp (botEquiv K D).toAlgHom.toRingHom,?_,
      fun a => congrArg e (botEquiv_def a)⟩
    intro x y
    obtain ⟨a,rfl⟩ := (botEquiv K D).symm.surjective x
    obtain ⟨b,rfl⟩ := (botEquiv K D).symm.surjective y
    change _ ↔ Divides V (e ((botEquiv K D) _)) (e ((botEquiv K D) _))
    rw [AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
    exact ((restrict_extension h ⊥) a b).symm.trans (he a b)
  | @insert x s _ ih =>
    intro K _ _ A h hi ta e he
    let F := algebraicClosure K⟮x⟯ D
    let E := F.restrictScalars K
    let U := B.comap E.val.toRingHom
    have j : IsValuedEmbedding U B (algebraMap E D) := extends_iff_comap.mpr rfl
    obtain ⟨ii,ij⟩ := immediateFactors (restrict_extension h E) j hi
    have closed (y : D) (hy : IsAlgebraic E y) : y ∈ Set.range (algebraMap E D) := by
      have ay : IsAlgebraic K⟮x⟯ y := by
        by_contra hn
        exact (Transcendental.algebraicClosure hn) hy
      exact ⟨⟨y,mem_algebraicClosure_iff.mpr ay⟩,rfl⟩
    have alg : letI := (residueMap j).toAlgebra
               Algebra.IsAlgebraic (Residue U) (Residue B) := by
      let := (residueMap j).toAlgebra
      constructor
      intro r
      obtain ⟨a,rfl⟩ := ij.2 r
      exact @isAlgebraic_algebraMap (Residue U) (Residue B) _ _ (residueMap j).toAlgebra _ a
    have te := (relative_closed j p ht closed alg).1
    have cp := (residueMap h).charP (residueMap h).injective p
    obtain ⟨f,hf,ef⟩ := smallDegree gen (restrict_extension h E) ii ta p hp.out cp he hv
      hκ (hd.of_injective E.val E.val.injective) hs (degreeBound (K := K) x)
    obtain ⟨G,sg,g,hg,eg⟩ := ih j ij te hf
    refine ⟨G.restrictScalars K,?_,g,hg,fun a => (eg (algebraMap K E a)).trans (ef a)⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|hy
    · have m : y ∈ E := F.algebraMap_mem (AdjoinSimple.gen K y)
      exact G.algebraMap_mem (⟨y,m⟩ : E)
    · exact sg hy

private lemma extendImmediate (gen : Laws.immediateGenerator.{v}) [Algebra K D]
    (p : ℕ) [Fact p.Prime] [CharP (Residue B) p] (ht : Tame B) (hv : Henselian V)
    (hκ : ℵ₀ ≤ κ) (hd : HasCardinalLT D κ) (hs : Saturated (threeSorted V) κ)
    (h : IsValuedEmbedding A B (algebraMap K D)) (hi : Immediate h) (ta : Tame A)
    {e : K →+* L} (he : IsValuedEmbedding A V e) :
    ∃ f : D →+* L, IsValuedEmbedding B V f ∧ ∀ a : K, f (algebraMap K D a) = e a := by
  apply diagram h hi hκ hd hs
  intro s
  obtain ⟨F,hF,f,hf,ef⟩ := finiteStep gen p ht hv hκ hd hs s h hi ta he
  let i := IntermediateField.inclusion (adjoin_le_iff.mpr hF)
  have v : IsValuedEmbedding (B.comap (adjoin K (s : Set D)).val.toRingHom)
      (B.comap F.val.toRingHom) i.toRingHom := extends_iff_comap.mpr rfl
  exact ⟨f.comp i.toRingHom,embedding_comp v hf,ef⟩

end RelLift

theorem relativeEmbedding_conditional.{a,b,c,d} :
    Laws.embedCore.{a,b,c,d} → Laws.immediateGenerator.{b} →
    Laws.relativeEmbedding.{a,b,c,d} := by
  intro core gen K _ D _ L _ _ _ A B C i k p _ _ ha da pa tb hc tf κ hκ hd hs σ τ sm sv sr
  obtain ⟨E,_,te,⟨j,ij⟩,_,f,hf,fv,fr⟩ :=
    core i k p ha da pa tb hc tf κ hκ hd hs σ τ sm sv sr
  obtain ⟨g,hg,eg⟩ := RelLift.extendImmediate gen p tb hc hκ hd hs j ij te hf
  have comm (a : K) : g (algebraMap K D a) = algebraMap K L a :=
    (eg (algebraMap K E a)).trans (f.commutes a)
  let G : D →ₐ[K] L := { g with commutes' := comm }
  refine ⟨G,hg,immediatePrescribed j ij hg σ τ ?_ ?_⟩
  · intro u
    obtain ⟨x,rfl⟩ := finiteValue_surjective _ u
    rw [valueMap_finiteValue]
    let y := Units.map E.val.toRingHom.toMonoidHom x
    have eq : WithTop.map (valueMap hg) (value B y) = WithTop.map σ (value B y) :=
      ((side_embeddings hg).2.2.2.2.2.2.1 y).trans
        ((congrArg (value C) (eg x)).trans (fv x))
    rw [value_unit,WithTop.map_coe,WithTop.map_coe] at eq
    exact WithTop.coe_injective eq
  · intro r
    obtain ⟨x,rfl⟩ := residue_surj _ r
    rw [residueMap_residue,residueMap_residue]
    exact (congrArg (residue C) (eg x)).trans (fr x)

end JointFoundations.FND03.Valued

universe v8_closure_4a6a4ec3bc6b5e83_u0 v8_closure_4a6a4ec3bc6b5e83_u1 v8_closure_4a6a4ec3bc6b5e83_u2 v8_closure_4a6a4ec3bc6b5e83_u3
theorem _root_.«JointFoundations».«FND03».«Valued».«relativeEmbedding» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«relativeEmbedding».{v8_closure_4a6a4ec3bc6b5e83_u0, v8_closure_4a6a4ec3bc6b5e83_u1, v8_closure_4a6a4ec3bc6b5e83_u2, v8_closure_4a6a4ec3bc6b5e83_u3} :=
  @_root_.«JointFoundations».«FND03».«Valued».«relativeEmbedding_conditional».{v8_closure_4a6a4ec3bc6b5e83_u0, v8_closure_4a6a4ec3bc6b5e83_u1, v8_closure_4a6a4ec3bc6b5e83_u2, v8_closure_4a6a4ec3bc6b5e83_u3} (@_root_.«JointFoundations».«FND03».«Valued».«embedCore».{v8_closure_4a6a4ec3bc6b5e83_u0, v8_closure_4a6a4ec3bc6b5e83_u1, v8_closure_4a6a4ec3bc6b5e83_u2, v8_closure_4a6a4ec3bc6b5e83_u3}) (@_root_.«JointFoundations».«FND03».«Valued».«immediateGenerator».{v8_closure_4a6a4ec3bc6b5e83_u1})
