import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoordinateDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoefficientLift
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FrobeniusBasis
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOne
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open Set Submodule IntermediateField RankOne
open private row_value from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
open private change_base same_trans same_adjoin from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoefficientLift
open private pow_small dense_near from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOne
universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F]
  {A : ValuationSubring K} {B : ValuationSubring F}
local notation "ρ" => IsLocalRing.residue
set_option maxHeartbeats 1000000

lemma rankOne_of_rank (hr : valuationRank B = 1) : IsRankOne (Gamma B) := by
  constructor
  · by_contra! hs
    have h : valuationRank B ≤ 0 := by
      refine iSup_le fun n => iSup_le fun ⟨c,hc,_⟩ => ?_
      cases n with
      | zero => simp
      | succ n =>
        have e : c 0 = c 1 := by
          ext x
          rw [Subsingleton.elim x 0]
          simp
        exact False.elim ((hc (show (0 : Fin (n+2)) < 1 by simp)).ne e)
    simp [hr] at h
  intro H hc hn
  by_contra ht
  have h : 2 ≤ valuationRank B := by
    let c : Fin 3 → AddSubgroup (Gamma B) := ![⊥, H, ⊤]
    have e : StrictMono c ∧ ∀ i, Set.OrdConnected (c i : Set (Gamma B)) := by
      constructor
      · intro a b h
        have l := bot_lt_iff_ne_bot.mpr hn
        have r := lt_top_iff_ne_top.mpr ht
        fin_cases a <;> fin_cases b <;> first | exact l | exact r | exact l.trans r | simp at h
      · intro i
        fin_cases i
        · change Set.OrdConnected ((⊥ : AddSubgroup (Gamma B)) : Set (Gamma B))
          simp; infer_instance
        · exact hc
        · change Set.OrdConnected ((⊤ : AddSubgroup (Gamma B)) : Set (Gamma B))
          simp; infer_instance
    unfold valuationRank
    exact le_iSup_of_le 2 (le_iSup_of_le ⟨c,e⟩ (by norm_num))
  rw [hr] at h
  norm_num at h

open UniformSpace Topology in
lemma henselization_near {E : Type v} [Field E] [Algebra E F] {V : ValuationSubring E}
    (hr : IsRankOne (Gamma B)) (hh : IsHenselization.{v,v,v} V B)
    (x : F) (r : F) (hn : r ≠ 0) :
    ∃ a : E, B.valuation (x - algebraMap E F a) < B.valuation r := by
  let w := B.valuation.comap (algebraMap E F)
  let : _root_.Valued E B.ValueGroup := Valued.mk' w
  let f : E →+* Completion E := Completion.coeRingHom
  let v := Valued.v (R := Completion E)
  have hf : IsValuedEmbedding V v.valuationSubring f := by
    intro a b
    rw [hh.2.1]
    have eq := v.isEquiv_valuation_valuationSubring
    have ev (a : E) : v (f a) = B.valuation (algebraMap E F a) :=
      Valued.valuedCompletion_apply a
    unfold Divides
    rw [← ev, ← ev]
    exact eq _ _
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hh.extend_unique (RankOne.hensel (pow_small B hr)) hf
  have near : ∀ᶠ y : Completion E in 𝓝 (g x), v.restrict (y - g x) < v.restrict (g r) := by
    apply Valued.mem_nhds.mpr
    exact ⟨Units.mk0 _ (v.restrict.ne_zero_iff.mpr ((map_ne_zero g).mpr hn)), fun _ h => h⟩
  obtain ⟨a,ha⟩ := dense_near (show DenseRange f from Completion.denseRange_coe) near
  refine ⟨a, ?_⟩
  rw [B.valuation.map_sub_swap]
  apply lt_of_not_ge
  intro he
  have e := (hg (algebraMap E F a - x) r).mp he
  have le := (v.isEquiv_valuation_valuationSubring _ _).mpr e
  rw [map_sub, show g (algebraMap E F a) = f a from DFunLike.congr_fun eg a] at le
  exact ha.not_ge ((v.restrict_le_iff).mpr le)


private lemma representatives (A : ValuationSubring K) (D : Subfield K)
    (hD : residue A '' (D : Set K) = univ) :
    ∃ f : Residue A → A, ∀ a, (f a : K) ∈ D ∧ ρ A (f a) = a := by
  refine Classical.axiomOfChoice (r := fun a (x : A) => (x : K) ∈ D ∧ ρ A x = a) ?_
  intro a
  by_cases ha : a = 0
  · exact ⟨0,D.zero_mem,(map_zero _).trans ha.symm⟩
  obtain ⟨x,hx,rfl⟩ := (show a ∈ residue A '' (D : Set K) by rw [hD]; trivial)
  have hm : x ∈ A := by by_contra hn; exact ha (residue_nonintegral A x hn)
  exact ⟨⟨x,hm⟩,hx,(residue_integral A ⟨x,hm⟩).symm⟩

section
variable [Algebra K F] {i : IsValuedEmbedding A B (algebraMap K F)}
  {p : ℕ} {S : Set (Residue B)} {M : Subfield F} {b : Residue B → F}

private lemma liftChains (hS : ChainBasis i p S)
    (hM : residue B '' (M : Set F) = univ) :
    ∃ b : Residue B → F, b 1 = 1 ∧
      ∀ x ∈ S, b x ∈ M ∧ b x ∈ B ∧ residue B (b x) = x ∧ b (x^p) = b x ^ p := by
  classical
  obtain ⟨f,hf⟩ := representatives B M hM
  obtain ⟨_,_,_,_,_,⟨hm,hi,hs⟩,_⟩ := hS
  let H := S \ ((fun x : Residue B => x ^ p) '' S)
  let P := fun z : Residue B × ℕ => z.1 ^ (p ^ z.2)
  let Q := fun z : Residue B × ℕ => (f z.1 : F) ^ (p ^ z.2)
  let b := fun a => if a = (1 : Residue B) then (1 : F)
    else Q (Function.invFunOn P (H ×ˢ univ) a)
  have e (z : Residue B × ℕ) (hz : z ∈ H ×ˢ (univ : Set ℕ)) : b (P z) = Q z := by
    have hn : P z ≠ 1 := (hm hz).2
    simp only [b,ite_eq_right hn]
    exact congrArg Q (hi.leftInvOn_invFunOn hz)
  have one : b 1 = 1 := ite_eq_left rfl
  refine ⟨b,one,?_⟩
  intro x hx
  by_cases he : x = 1
  · simp [he,one,(residue_arithmetic B).2.1]
  obtain ⟨⟨a,n⟩,hz,rfl⟩ := hs ⟨hx,he⟩
  change b (P (a,n)) ∈ M ∧ _
  have eq : (P (a,n))^p = P (a,n+1) := by simp [P,pow_succ,pow_mul]
  change _ ∧ b (P (a,n)) ∈ B ∧ residue B (b (P (a,n))) = P (a,n) ∧
    b ((P (a,n))^p) = b (P (a,n)) ^ p
  rw [eq,e _ hz,e (a,n+1) ⟨hz.1,trivial⟩]
  refine ⟨M.pow_mem (hf a).1 _,B.pow_mem (f a).property _,?_,by simp [Q,pow_succ,pow_mul]⟩
  change residue B ((f a ^ (p^n) : B) : F) = _
  rw [residue_integral,map_pow,(hf a).2]

private lemma minimumValue (hS : ChainBasis i p S)
    (hb : ∀ x ∈ S, b x ∈ M ∧ b x ∈ B ∧ residue B (b x) = x ∧ b (x^p) = b x ^ p)
    (s : Finset S) (c : S → K) (m : S) (hm : m ∈ s)
    (hle : ∀ j ∈ s, Divides A (c m) (c j)) :
    value B (∑ j ∈ s, c j • b j) = value B (algebraMap K F (c m)) := by
  classical
  let y : s → B := fun j => ⟨b j.val,(hb _ j.val.property).2.1⟩
  let := (residueMap i).toAlgebra
  have hy : LinearIndependent (Residue A) (fun j => ρ B (y j)) := by
    have he : (fun j => ρ B (y j)) = (fun j : s => (j.val.val : Residue B)) := by
      funext j
      exact (residue_integral B (y j)).symm.trans (hb _ j.val.property).2.2.1
    rw [he]
    exact hS.2.1.comp (fun j : s => j.val) Subtype.val_injective
  simp only [Algebra.smul_def]
  rw [← Finset.sum_attach]
  exact row_value i y hy (fun j => c j.val) ⟨m,hm⟩ (fun j => hle _ j.property)

private lemma smallResidue (x y : B) (he : ρ B x = ρ B y) :
    B.valuation ((x : F) - y) < 1 := by
  have e := (residue_eq_iff B x y).mp (by rw [residue_integral,residue_integral,he])
  rw [← value_one B, lt_iff_not_ge, value_le_iff,map_one] at e
  exact lt_of_not_ge e

private lemma pSmall (B : ValuationSubring F) (p : ℕ) [CharP (Residue B) p] :
    B.valuation (p : F) < 1 := by
  simpa using smallResidue (B := B) (p : B) 0 (by simp)

private lemma discreteStep (hM : ∀ x ∈ M, x ≠ 0 → ∃ n : ℤ,
    B.valuation x = B.valuation ((p : F)^n)) (hp : B.valuation (p : F) < 1)
    {x : F} (hx : x ∈ M) (he : B.valuation x < 1) :
    B.valuation x ≤ B.valuation (p : F) := by
  by_cases hn : x = 0
  · simp [hn]
  obtain ⟨n,e⟩ := hM x hx hn
  rw [map_zpow₀] at e
  rw [e] at he ⊢
  by_cases hz : B.valuation (p : F) = 0
  · by_cases h : n = 0
    · simp [h] at he
    simp [hz,zero_zpow _ h]
  have h := (zpow_lt_one_iff_right_of_lt_one₀ (pos_of_ne_zero hz) hp).mp he
  exact (zpow_le_zpow_iff_right_of_lt_one₀ (pos_of_ne_zero hz) hp (m := n) (n := 1) |>.mpr
    (by omega) |>.trans (by simp))

private lemma expandIntegral {D : Subfield K}
    (hD : residue A '' (D : Set K) = univ)
    (hd : ∀ x ∈ D, algebraMap K F x ∈ M)
    (hM : ∀ x ∈ M, x ≠ 0 → ∃ n : ℤ, B.valuation x = B.valuation ((p : F)^n))
    (hp : B.valuation (p : F) < 1)
    (hS : ChainBasis i p S)
    (hb : ∀ x ∈ S, b x ∈ M ∧ b x ∈ B ∧ residue B (b x) = x ∧ b (x^p) = b x ^ p)
    (x : F) (hx : x ∈ M) (hi : x ∈ B) :
    ∃ (s : Finset S) (c : S → K), (∀ j, c j ∈ D ∧ c j ∈ A) ∧
      value B (p : F) ≤ value B (x - ∑ j ∈ s, c j • b j) := by
  classical
  let := (residueMap i).toAlgebra
  obtain ⟨f,hf⟩ := representatives A D hD
  let z : B := ⟨x,hi⟩
  have hs : ρ B z ∈ span (Residue A) S := by rw [hS.2.2.1]; trivial
  obtain ⟨c,ec⟩ := (Finsupp.mem_span_iff_linearCombination (Residue A) S _).mp hs
  let y : S → B := fun j => ⟨b j.val,(hb _ j.property).2.1⟩
  let w := ∑ j ∈ c.support, integralMap i (f (c j)) * y j
  have ew : ρ B w = ρ B z := by
    have ey (j : S) : ρ B (y j) = j.val :=
      (residue_integral B (y j)).symm.trans (hb _ j.property).2.2.1
    rw [← ec,Finsupp.linearCombination_apply]
    simp only [w,map_sum,map_mul,ey,
      Finsupp.sum,Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro j _
    change residueMap i (ρ A (f (c j))) * _ = _
    rw [(hf _).2]
    rfl
  refine ⟨c.support,fun j => f (c j),fun j => ⟨(hf _).1,(f _).property⟩,?_⟩
  rw [value_le_iff]
  simp only [Algebra.smul_def]
  apply discreteStep hM hp
  · exact M.sub_mem hx (M.sum_mem fun j _ => M.mul_mem (hd _ (hf (c j)).1) (hb _ j.property).1)
  · have hw := smallResidue z w ew.symm
    change B.valuation (x - B.subtype (∑ j ∈ c.support, _)) < 1 at hw
    rw [map_sum] at hw
    exact hw
end

private lemma closedRange [IsAlgClosed K] (e : K ≃+* F) : IsAlgClosed F := by
  apply IsAlgClosed.of_exists_root
  intro q _ hq
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (q.map e.symm.toRingHom)
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hq).ne')
  refine ⟨e x, e.symm.injective ?_⟩
  rw [map_zero, Polynomial.IsRoot.def.mp hx |>.symm, Polynomial.eval_map]
  simpa using (Polynomial.eval₂_at_apply (p := q) e.symm.toRingHom (e x)).symm

private lemma spanIncl {R : Type*} [Field R] [Algebra K R] [Algebra F R]
    (eq : range (algebraMap K R) = range (algebraMap F R)) (S : Set R) :
    (span K S : Set R) ⊆ (span F S : Set R) := by
  intro x hx
  change x ∈ span K S at hx
  change x ∈ span F S
  induction hx using Submodule.span_induction with
  | mem _ h => exact subset_span h
  | zero => exact zero_mem _
  | add _ _ _ _ h k => exact add_mem h k
  | smul a x _ h =>
    obtain ⟨b,hb⟩ := (show algebraMap K R a ∈ range (algebraMap F R) by rw [← eq]; exact ⟨_,rfl⟩)
    simpa only [Algebra.smul_def,hb] using (span F S).smul_mem b h

private lemma spanTransfer {R : Type*} [Field R] [Algebra K R] [Algebra F R]
    (eq : range (algebraMap K R) = range (algebraMap F R)) (S : Set R) :
    (span K S : Set R) = (span F S : Set R) := by
  exact Subset.antisymm (spanIncl eq S) (spanIncl eq.symm S)

theorem coordinateChains : Laws.coordinateChains.{u,v} := by
  intro K _ F _ _ A B i p t h
  obtain ⟨⟨hp,hc,ha,_⟩,ht,H,_,_,hf,j,_,_,hs,hr⟩ := h
  let U := B.comap (algebraMap H F)
  let k := (residueMap i).fieldRange
  let R := Residue B
  let := (residueMap i).toAlgebra
  let := (residueMap j).toAlgebra
  have := residue_algClosed A
  have : IsAlgClosed k := closedRange (residueMap i).rangeRestrictFieldEquiv
  have : CharP k p := k.subtype.charP k.subtype.injective p
  have : Fact p.Prime := ⟨hp⟩
  have eq : range (algebraMap (Residue A) R) = range (algebraMap k R) := by
    exact (Subtype.range_coe_subtype (p := fun x => x ∈ k)).symm
  let x := residue B t
  let e := RatFunc.algEquivOfTranscendental x (same_trans eq.symm ht.2)
  let f := (k⟮x⟯.val.comp e.toAlgHom)
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) R :=
    IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have er : range (algebraMap (Residue U) R) = range (algebraMap (RatFunc k) R) := by
    rw [show range (algebraMap (Residue U) R) = ((Residue A)⟮x⟯ : Set R) from hr,
      same_adjoin eq]
    exact (show range ((fun a : k⟮x⟯ => (a : R)) ∘ e) = _ from
      (e.surjective.range_comp _).trans (Subtype.range_coe_subtype (p := fun a => a ∈ k⟮x⟯))).symm
  have : FiniteDimensional (Residue U) R := (fundamental_inequality j hf).2.1
  have : Algebra.IsSeparable (Residue U) R := hs
  obtain ⟨d,ed⟩ := change_base er
  have := Module.Finite.of_equiv_equiv d (RingEquiv.refl R) ed
  have := Algebra.IsSeparable.of_equiv_equiv d (RingEquiv.refl R) ed
  obtain ⟨_,_,T,S,_,_,_,inc,es,li,sp,nc,bij,pow⟩ := frobenius_basis k R p
  let := (residueMap i).rangeRestrictFieldEquiv.toRingHom.toAlgebra
  have : IsScalarTower (Residue A) k R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have one : (1 : R) ∈ S := es.symm ▸ mem_insert _ _
  refine ⟨S,one,li.restrict_scalars' (Residue A),?_,?_,?_,bij,(spanTransfer eq _).trans pow⟩
  · exact SetLike.coe_injective ((spanTransfer eq S).trans (by rw [sp]; rfl))
  · intro a h
    rw [es] at h ⊢
    rcases h with rfl|h
    · simp
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨_,inc n (mem_image_of_mem _ hn)⟩)
  · exact fun a h ne he => nc a h ne (eq ▸ (show a ∈ range (algebraMap (Residue A) R) from he))

namespace CoordinateApprox
variable [Algebra K F] {W : Submodule K F} {x y : F}

def Near (B : ValuationSubring F) (W : Submodule K F) (x : F) : Prop :=
  ∀ r : B.ValueGroup, r ≠ 0 → ∃ a ∈ W, B.valuation (x-a) < r

lemma near_mem (B : ValuationSubring F) (hx : x ∈ W) : Near B W x :=
  fun _ hr => ⟨x,hx,by rw [sub_self,map_zero]; exact pos_of_ne_zero hr⟩

lemma Near.limit (h : ∀ r : B.ValueGroup, r ≠ 0 → ∃ a, Near B W a ∧ B.valuation (x-a) < r) :
    Near B W x := by
  intro r hr
  obtain ⟨a,ha,ha'⟩ := h r hr
  obtain ⟨b,hb,hb'⟩ := ha r hr
  exact ⟨b,hb,by simpa using B.valuation.map_add_lt ha' hb'⟩

lemma Near.add (hx : Near B W x) (hy : Near B W y) : Near B W (x+y) := by
  intro r hr
  obtain ⟨a,ha,ha'⟩ := hx r hr
  obtain ⟨b,hb,hb'⟩ := hy r hr
  exact ⟨a+b,W.add_mem ha hb,by rw [add_sub_add_comm]; exact B.valuation.map_add_lt ha' hb'⟩

lemma Near.mulRight (hx : Near B W x) (hy : ∀ a ∈ W, Near B W (a*y)) : Near B W (x*y) := by
  by_cases hn : y = 0
  · rw [hn,mul_zero]; exact near_mem B W.zero_mem
  apply Near.limit
  intro r hr
  have hn' := B.valuation.ne_zero_iff.mpr hn
  obtain ⟨a,ha,ha'⟩ := hx _ (div_ne_zero hr hn')
  exact ⟨a*y,hy _ ha,by rw [← sub_mul,map_mul]; exact (lt_div_iff₀ (pos_of_ne_zero hn')).mp ha'⟩

lemma Near.smul (hx : Near B W x) (c : K) : Near B W (c • x) := by
  rw [Algebra.smul_def,mul_comm]
  apply hx.mulRight
  intro a ha
  rw [mul_comm,← Algebra.smul_def]
  exact near_mem B (W.smul_mem c ha)

lemma Near.sub (hx : Near B W x) (hy : Near B W y) : Near B W (x-y) := by
  simpa [sub_eq_add_neg] using hx.add (hy.smul (-1 : K))

lemma near_mul {s : Set F}
    (h : ∀ a ∈ s, ∀ b ∈ s, Near B (span K s) (a*b))
    (hx : Near B (span K s) x) (hy : Near B (span K s) y) :
    Near B (span K s) (x*y) := by
  apply hx.mulRight
  intro a ha
  rw [mul_comm]
  apply hy.mulRight
  intro b hb
  induction ha using Submodule.span_induction with
  | zero => rw [mul_zero]; exact near_mem B (zero_mem _)
  | add a c _ _ i j => rw [mul_add]; exact i.add j
  | smul c a _ ih => rw [mul_smul_comm]; exact ih.smul _
  | mem a ha =>
    induction hb using Submodule.span_induction with
    | zero => rw [zero_mul]; exact near_mem B (zero_mem _)
    | add b c _ _ i j => rw [add_mul]; exact i.add j
    | smul c b _ ih => rw [smul_mul_assoc]; exact ih.smul _
    | mem b hb => exact h b hb a ha

lemma contract (hr : IsRankOne (Gamma B)) {q : B.ValueGroup} (hq : q < 1)
    (P : F → Prop) (hz : P 0) (incl : ∀ a, P a → Near B W a)
    (step : ∀ a, P a → ∃ b, P b ∧
      B.valuation (x-b) ≤ q * B.valuation (x-a)) : Near B W x := by
  by_cases hn : x = 0
  · subst x; exact near_mem B W.zero_mem
  have iter (n : ℕ) : ∃ a, P a ∧ B.valuation (x-a) ≤ q^n * B.valuation x := by
    induction n with
    | zero => exact ⟨0,hz,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha,e⟩ := ih
      obtain ⟨b,hb,d⟩ := step a ha
      exact ⟨b,hb,d.trans (by rw [pow_succ',mul_assoc]; exact mul_le_mul_of_nonneg_left e zero_le)⟩
  apply Near.limit
  intro r h
  have nv := B.valuation.ne_zero_iff.mpr hn
  obtain ⟨n,hq'⟩ := pow_small B hr _ _ hq (div_ne_zero h nv)
  obtain ⟨a,ha,e⟩ := iter n
  exact ⟨a,incl a ha,e.trans_lt ((lt_div_iff₀ (pos_of_ne_zero nv)).mp hq')⟩

/-- Normalize by a power of p in the coefficient field. The error shrinks by
at least v(p) at each step, and is zero after one step when p vanishes. -/
lemma nearCoefficientField {M : Subfield F} {p : ℕ}
    (hr : IsRankOne (Gamma B)) (hp : B.valuation (p : F) < 1)
    (hM : ∀ x ∈ M, x ≠ 0 → ∃ n : ℤ, B.valuation x = B.valuation ((p : F)^n))
    (step : ∀ z ∈ M, z ∈ B → ∃ y ∈ M, y ∈ W ∧ B.valuation (z-y) ≤ B.valuation (p : F))
    (hx : x ∈ M) : Near B W x := by
  apply contract hr hp (fun a => a ∈ M ∧ a ∈ W) ⟨M.zero_mem,W.zero_mem⟩
    (fun _ h => near_mem B h.2)
  intro a ha
  by_cases hn : x-a = 0
  · exact ⟨a,ha,by simp [hn]⟩
  obtain ⟨n,en⟩ := hM _ (M.sub_mem hx ha.1) hn
  let d := (p : F)^n
  have ed : B.valuation (x-a) = B.valuation d := en
  have hd : d ≠ 0 := B.valuation.ne_zero_iff.mp (ed ▸ B.valuation.ne_zero_iff.mpr hn)
  have dm : d ∈ M := M.zpow_mem (natCast_mem M p) n
  have hi : (x-a)/d ∈ B := B.mem_of_valuation_le_one _ (by
    rw [map_div₀,ed,div_self (B.valuation.ne_zero_iff.mpr hd)])
  obtain ⟨y,hy,hw,e⟩ := step _ (M.div_mem (M.sub_mem hx ha.1) dm) hi
  have yw : y*d ∈ W := by
    simpa only [Algebra.smul_def,map_zpow₀,map_natCast,mul_comm,d] using W.smul_mem ((p : K)^n) hw
  refine ⟨a+y*d,⟨M.add_mem ha.1 (M.mul_mem hy dm), W.add_mem ha.2 yw⟩,?_⟩
  have eq : x-(a+y*d) = ((x-a)/d-y)*d := by rw [sub_mul,div_mul_cancel₀ _ hd,sub_sub]
  rw [eq,map_mul,ed]
  exact mul_le_mul_of_nonneg_right e zero_le

/-- The least coefficient value also supplies a normalizing scalar for
every nonzero element of the closure of the span. -/
lemma normalizer {S : Set (Residue B)} {b : Residue B → F}
    {i : IsValuedEmbedding A B (algebraMap K F)} {p : ℕ} {M : Subfield F}
    (hS : ChainBasis i p S)
    (hb : ∀ x ∈ S, b x ∈ M ∧ b x ∈ B ∧ residue B (b x) = x ∧ b (x^p) = b x ^ p)
    (hx : Near B (span K (b '' S)) x) (hn : x ≠ 0) :
    ∃ c : K, B.valuation x = B.valuation (algebraMap K F c) := by
  classical
  obtain ⟨y,hy,ey⟩ := hx _ (B.valuation.ne_zero_iff.mpr hn)
  have e : B.valuation x = B.valuation y := by
    simpa using (B.valuation.map_sub_eq_of_lt_left ey).symm
  rw [image_eq_range] at hy
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  have hs : c.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : y = 0 := by simpa [Finsupp.sum,h] using hc.symm
    exact (B.valuation.ne_zero_iff.mpr hn) (e.trans (by simp [hz]))
  obtain ⟨m,hm,hmax⟩ := c.support.exists_max_image (fun j => A.valuation (c j)) hs
  have eq := minimumValue hS hb c.support c m hm hmax
  refine ⟨c m,e.trans ?_⟩
  rw [← hc]
  exact le_antisymm ((value_le_iff B _ _).mp eq.ge) ((value_le_iff B _ _).mp eq.le)

lemma nearInverse {M : Subfield F}
    (hr : IsRankOne (Gamma B)) (hm : residue B '' (M : Set F) = univ)
    (hi : ∀ a ∈ M, Near B W a)
    (mul : ∀ {a b}, Near B W a → Near B W b → Near B W (a*b))
    (hx : Near B W x) (hn : x ≠ 0)
    (norm : ∃ c : K, B.valuation x = B.valuation (algebraMap K F c)) :
    Near B W x⁻¹ := by
  obtain ⟨c,hc⟩ := norm
  let d := algebraMap K F c
  have hd : B.valuation d ≠ 0 := hc ▸ B.valuation.ne_zero_iff.mpr hn
  have hv : B.valuation (x/d) = 1 := by rw [map_div₀,hc]; exact div_self hd
  let z : B := ⟨x/d,B.mem_of_valuation_le_one _ hv.le⟩
  obtain ⟨f,hf⟩ := representatives B M hm
  let a := f (ρ B z)
  have ha : B.valuation ((a : F) - x/d) < 1 := smallResidue a z (hf _).2
  have eq : B.valuation (a : F) = 1 := by
    have h := B.valuation.map_add_eq_of_lt_right (ha.trans_eq hv.symm)
    rw [sub_add_cancel,hv] at h
    exact h
  have na := B.valuation.ne_zero_iff.mp (eq.trans_ne one_ne_zero)
  let y := (a : F)⁻¹ * d⁻¹
  have hy : Near B W y := by
    simpa only [Algebra.smul_def,map_inv₀,mul_comm,y,d] using
      (hi _ (M.inv_mem (hf (ρ B z)).1)).smul c⁻¹
  have hq : B.valuation (1-x*y) < 1 := by
    have e : 1-x*y = ((a : F)-x/d)/(a : F) := by
      rw [sub_div,div_self na]; simp only [div_eq_mul_inv,y]; ring
    rw [e,map_div₀,eq,div_one]
    exact ha
  apply contract hr hq (Near B W) (near_mem _ W.zero_mem) (fun _ h => h)
  intro u hu
  refine ⟨u + (1-x*u)*y,hu.add (mul ((hi 1 M.one_mem).sub (mul hx hu)) hy),?_⟩
  have e : x⁻¹ - (u + (1-x*u)*y) = (1-x*y)*(x⁻¹-u) := by field_simp; ring
  rw [e,map_mul]

lemma nearAll {M : Subfield F} {S : Set (Residue B)} {b : Residue B → F}
    {i : IsValuedEmbedding A B (algebraMap K F)} {p : ℕ}
    (hr : IsRankOne (Gamma B)) (hm : residue B '' (M : Set F) = univ)
    (hh : IsHenselization.{v,v,v} (B.comap (algebraMap (adjoin K (M : Set F)) F)) B)
    (hS : ChainBasis i p S)
    (hb : ∀ x ∈ S, b x ∈ M ∧ b x ∈ B ∧ residue B (b x) = x ∧ b (x^p) = b x ^ p)
    (hi : ∀ a ∈ M, Near B (span K (b '' S)) a)
    (x : F) : Near B (span K (b '' S)) x := by
  let W := span K (b '' S)
  have hm' : ∀ {a c}, Near B W a → Near B W c → Near B W (a*c) := by
    intro _ _ ha hc
    refine near_mul (s := b '' S) ?_ ha hc
    rintro _ ⟨a,ha,rfl⟩ _ ⟨c,hc,rfl⟩
    exact hi _ (M.mul_mem (hb a ha).1 (hb c hc).1)
  let N : Subfield F := {
    carrier := {a | Near B W a}
    zero_mem' := near_mem B W.zero_mem
    one_mem' := hi 1 M.one_mem
    add_mem' := fun ha hc => Near.add ha hc
    mul_mem' := fun ha hc => hm' ha hc
    neg_mem' := by
      intro a ha
      change Near B W a at ha
      change Near B W (-a)
      simpa using ha.smul (-1 : K)
    inv_mem' := by
      intro a ha
      change Near B W a⁻¹
      by_cases hn : a = 0
      · rw [hn,inv_zero]; exact near_mem B W.zero_mem
      exact nearInverse hr hm hi hm' ha hn (normalizer hS hb ha hn) }
  let E := adjoin K (M : Set F)
  have le : E.toSubfield ≤ N := by
    unfold E
    rw [adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    rintro _ (⟨c,rfl⟩ | ha)
    · change Near B W (algebraMap K F c)
      simpa only [Algebra.smul_def,mul_one] using (hi _ M.one_mem).smul c
    · exact hi _ ha
  apply Near.limit
  intro r hr'
  obtain ⟨d,rfl⟩ := B.valuation_surjective r
  obtain ⟨a,ha⟩ := henselization_near hr hh x d (B.valuation.ne_zero_iff.mp hr')
  exact ⟨a,le a.property,ha⟩

end CoordinateApprox
open CoordinateApprox

theorem coordinateDensity : Laws.coordinateDensity.{u,v} := by
  intro K _ F _ _ A B i p t h S hS
  obtain ⟨D,hD,pD,a,_,_,hM,pM,hh⟩ := coefficientLift i p t h
  let : Algebra D F := ((algebraMap K F).comp D.subtype).toAlgebra
  let T := D⟮t⟯
  let M := T⟮(a : F)⟯.toSubfield
  have hd : ∀ x ∈ D, algebraMap K F x ∈ M := fun x hx =>
    T⟮(a : F)⟯.algebraMap_mem (algebraMap D T (⟨x,hx⟩ : D))
  have ht : t ∈ M := T⟮(a : F)⟯.algebraMap_mem (AdjoinSimple.gen D t)
  have : CharP (Residue B) p := h.1.2.1
  have hr := rankOne_of_rank h.1.2.2.2.2.1
  have hp := pSmall B p
  obtain ⟨b,one,hb⟩ := liftChains (M := M) hS hM
  have ex := expandIntegral hD hd pM hp hS hb
  refine ⟨D,M,b,hD,pD,hd,ht,hM,pM,hh,one,hb,minimumValue hS hb,?_,ex⟩
  let : Module D F := Algebra.toModule
  have hiD (z : F) (hz : z ∈ M) : Near B (span D (b '' S)) z := by
    refine nearCoefficientField hr hp (M := M) pM ?_ hz
    intro w hw hw'
    obtain ⟨s,c,hc,ec⟩ := ex w hw hw'
    refine ⟨_,?_,?_,(value_le_iff B _ _).mp ec⟩
    · apply M.sum_mem
      intro j _
      rw [Algebra.smul_def]
      exact M.mul_mem (hd _ (hc j).1) (hb _ j.property).1
    · apply sum_mem
      intro j _
      have hj : b j ∈ span D (b '' S) := subset_span (mem_image_of_mem b j.property)
      rw [Algebra.smul_def]
      have hsm := (span D (b '' S)).smul_mem (⟨c j,(hc j).1⟩ : D) hj
      rw [Algebra.smul_def] at hsm
      exact hsm
  have hi (z : F) (hz : z ∈ M) : Near B (span K (b '' S)) z := by
    intro r hn
    obtain ⟨y,hy,ey⟩ := hiD z hz r hn
    refine ⟨y,?_,ey⟩
    clear ey
    induction hy using Submodule.span_induction with
    | mem _ h => exact subset_span h
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul d y _ ih =>
      rw [Algebra.smul_def]
      have hs := (span K (b '' S)).smul_mem (d : K) ih
      rw [Algebra.smul_def] at hs
      exact hs
  intro x γ
  obtain ⟨r,rfl⟩ := finiteValue_surjective B γ
  obtain ⟨y,hy,he⟩ := nearAll hr hM hh hS hb hi x _ (B.valuation.ne_zero_iff.mpr r.ne_zero)
  refine ⟨y,hy,?_⟩
  rw [← value_unit,lt_iff_not_ge,value_le_iff]
  exact he.not_ge

end JointFoundations.FND03.Valued
