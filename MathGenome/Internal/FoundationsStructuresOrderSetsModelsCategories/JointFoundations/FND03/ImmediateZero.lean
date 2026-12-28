import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateZero
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ApproxEmbed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField ValuedSyntax
open private near_ac near_map near_iff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ApproxEmbed
open private immediate_criterion transport_eq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
universe u v w i k t
variable {K : Type u} [Field K] {L : Type v} [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L}

theorem immediateAngular : Laws.immediateAngular.{u,v,w,t} := by
  intro K _ L _ A B e h hi F _ M _ W D g f hg hf ac bc r hr z
  by_cases hz : z = 0
  · simpa [hz] using hr 0
  obtain ⟨a,ha⟩ := immediate_improve h hi z hz
  have hn : e a ≠ 0 := by
    intro he
    rw [he,sub_zero] at ha
    exact ha.false
  have hv : value B (e a) = value B z := by
    simpa using (value_sub_eq_min B z (z - e a) ha.ne).trans (min_eq_left ha.le)
  have hp : 0 < value B (z / e a - 1) := (near_iff hn).mpr (hv.trans_lt ha)
  rw [near_ac ((map_ne_zero_iff g g.injective).mpr hn) ((near_map hg _ _).mp hp) ac,
      near_ac ((map_ne_zero_iff f f.injective).mpr hn) ((near_map hf _ _).mp hp) bc]
  exact hr a

private theorem nat_unit [CharZero (Residue A)] (n : ℕ) (hn : n ≠ 0) :
    value A (n : K) = 0 := by
  apply (residue_ne_zero_iff A _).mp
  rw [← map_natCast A.subtype n]
  change residue A ((n : A) : K) ≠ 0
  rw [residue_integral, map_natCast]
  exact Nat.cast_ne_zero.mpr hn

variable [Algebra K L]

private theorem trace_bound [IsAlgClosure K L] [CharZero K]
    (hh : Henselian A) (h : IsValuedEmbedding A B (algebraMap K L))
    {E : Type w} [Field E] [Algebra K E] [FiniteDimensional K E]
    (f : E →ₐ[K] L) (x : E) :
    value B (f x) ≤ value B (algebraMap K L (Algebra.trace K E x)) := by
  classical
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  rw [trace_eq_sum_embeddings]
  generalize (Finset.univ : Finset (E →ₐ[K] L)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, (value_eq_top_iff B _).mpr rfl]; exact le_top
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (conjugate_values hh h f a x).le ih) (value_add_ge B _ _)

private theorem average_bound [IsAlgClosure K L] [CharZero (Residue A)]
    (hh : Henselian A) (h : IsValuedEmbedding A B (algebraMap K L)) (z : L) :
    ∃ s : K, ∀ a : K,
      value B (z - algebraMap K L a) ≤ value B (algebraMap K L s - algebraMap K L a) := by
  let : CharZero K := charZero_of_inj_zero fun n he => by
    by_contra hn
    have hv := nat_unit (A := A) n hn
    rw [(value_eq_top_iff A _).mpr he] at hv
    exact WithTop.top_ne_coe hv
  let E := K⟮z⟯
  let : FiniteDimensional K E := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  let d := Module.finrank K E
  have hd : d ≠ 0 := Module.finrank_pos.ne'
  have hn : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hv : value B (algebraMap K L (d : K)) = 0 := by
    have ht := (transport_eq h (d : K) 1).mpr ((nat_unit d hd).trans (value_one A).symm)
    rwa [map_one, value_one] at ht
  let x : E := AdjoinSimple.gen K z
  refine ⟨Algebra.trace K E x / d, fun a => ?_⟩
  have ht := trace_bound hh h E.val (x - algebraMap K E a)
  rw [map_sub, AlgHom.commutes, map_sub, Algebra.trace_algebraMap, nsmul_eq_mul] at ht
  rw [← map_sub, div_sub' hn, map_div₀, value_div, hv, sub_zero]
  exact ht

private theorem relative_average [IsAlgClosed L] [CharZero (Residue A)]
    (hh : Henselian A) (h : IsValuedEmbedding A B (algebraMap K L)) (z : L)
    (hz : IsAlgebraic K z) :
    ∃ s : K, ∀ a : K,
      value B (z - algebraMap K L a) ≤ value B (algebraMap K L s - algebraMap K L a) := by
  let C := algebraicClosure K L
  let V := B.comap C.val.toRingHom
  have e : IsValuedEmbedding V B C.val.toRingHom := extends_iff_comap.mpr rfl
  have f : IsValuedEmbedding A V (algebraMap K C) := by
    apply extends_iff_comap.mpr
    unfold V
    rw [ValuationSubring.comap_comap]
    exact extends_iff_comap.mp h
  obtain ⟨s,hs⟩ := average_bound hh f ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  refine ⟨s,fun a => ?_⟩
  have hp := (e _ _).mp ((divides_iff_value_le _ _ _).mpr (hs a))
  rw [map_sub,map_sub,divides_iff_value_le] at hp
  exact hp

theorem noAlgebraicLimitZero : Laws.noAlgebraicLimitZero.{u,v,i} := by
  intro K _ L _ _ _ A B _ hh h I _ _ c γ hc hn z hz hp
  obtain ⟨s,hs⟩ := relative_average hh h z hz
  apply hn s
  intro i
  obtain ⟨j,hj⟩ := exists_gt i
  have ht : γ i < value B (algebraMap K L s - algebraMap K L (c j)) :=
    (hc.1 hj).trans_le ((hp j).symm.le.trans (hs _))
  have hd := hc.2 i j hj
  simp only [Function.comp_apply] at hd ⊢
  rw [show algebraMap K L s - algebraMap K L (c i) =
    (algebraMap K L s - algebraMap K L (c j)) +
    (algebraMap K L (c j) - algebraMap K L (c i)) by abel,
    value_add_eq_min _ _ _ (hd.trans_lt ht).ne', hd, min_eq_right ht.le]

theorem immediateEmbedZero : Laws.immediateEmbedZero.{u,v,w,k,t} := by
  intro K _ L _ _ _ M _ _ A B D _ hh hB hD H hi x hx hn κ hk
  let := divStructure D
  intro hs
  let p := fun a : K => value B (x - algebraMap K L a)
  have hbetter : ∀ a, ∃ b, p a < p b := by
    intro a
    obtain ⟨d,hd⟩ := (immediate_criterion hB H).mp hi _
      (H.sub_mem hx (H.algebraMap_mem a)) (sub_ne_zero.mpr fun e => hn ⟨a,e.symm⟩)
    exact ⟨a+d, by unfold p; rw [map_add, ← sub_sub]; exact hd⟩
  obtain ⟨I,o,ne,_,nm,c,mono,co⟩ := cofinal_family p hbetter
  let γ := p ∘ c
  have hc : PseudoConvergent B (algebraMap K L ∘ c) γ := by
    refine ⟨mono,?_⟩
    intro i j hij
    have he : value B (x - algebraMap K L (c i)) < value B (x - algebraMap K L (c j)) :=
      mono hij
    simp only [Function.comp_apply]
    rw [show algebraMap K L (c j) - algebraMap K L (c i) =
      (x - algebraMap K L (c i)) - (x - algebraMap K L (c j)) by abel,
      value_sub_eq_min B _ _ he.ne, min_eq_left he.le]
    rfl
  have hbase : ∀ a : K, ¬ PseudoLimit B (algebraMap K L ∘ c) γ (algebraMap K L a) := by
    intro a ha
    obtain ⟨i,hi⟩ := co a
    have he : value B (x - algebraMap K L a) < value B (x - algebraMap K L (c i)) := hi
    have heq : p a = γ i := by
      rw [← ha i, Function.comp_apply, show algebraMap K L a - algebraMap K L (c i) =
        (x - algebraMap K L (c i)) - (x - algebraMap K L a) by abel,
        value_sub_eq_min B _ _ he.ne', min_eq_right he.le]
    exact hi.ne heq
  have halg := noAlgebraicLimitZero hh hB c γ hc hbase
  obtain ⟨ht,y,hy,_,hf⟩ := approxEmbed.{u,v,w,v,k,t} hB hD c γ x hc (fun _ => rfl) halg hk hs
  exact ⟨ht,y,hy,hf⟩

/-- Apply angular compatibility to the two realizations of a henselization.
The base need only exhaust the sides of its henselization. -/
theorem henselizationAngular [IsAlgClosure K L]
    (h : IsValuedEmbedding A B (algebraMap K L))
    {F : Type t} [Field F] {M : Type w} [Field M]
    {W : ValuationSubring F} {D : ValuationSubring M}
    (hw : Henselian W) (hd : Henselian D)
    {j : K →+* F} {k : K →+* M}
    (hj : IsValuedEmbedding A W j) (hk : IsValuedEmbedding A D k)
    (ac : Angular W) (bc : Angular D) (r : Residue W → Residue D)
    (hr : ∀ a : K, r (ac.val (j a)) = bc.val (k a)) :
    ∃ H : IntermediateField K L, IsHenselizationIn.{u,v,0} A B H ∧
      ImmediateIntermediate A B H ∧
      ∃ (g : H →+* F) (f : H →+* M),
        IsValuedEmbedding (B.comap H.val.toRingHom) W g ∧
        IsValuedEmbedding (B.comap H.val.toRingHom) D f ∧
        g.comp (algebraMap K H) = j ∧ f.comp (algebraMap K H) = k ∧
        ∀ z : H, r (ac.val (g z)) = bc.val (f z) := by
  obtain ⟨H,hh,hi,_⟩ := henselization_exists.{u,v,0} h
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hh.2.extend_unique hw hj
  obtain ⟨f,⟨hf,ef⟩,_⟩ := hh.2.extend_unique hd hk
  refine ⟨H,hh,hi,g,f,hg,hf,eg,ef,?_⟩
  obtain ⟨e,he⟩ := hi
  apply immediateAngular e he g f hg hf ac bc r
  rw [← eg, ← ef] at hr
  exact hr

end JointFoundations.FND03.Valued
