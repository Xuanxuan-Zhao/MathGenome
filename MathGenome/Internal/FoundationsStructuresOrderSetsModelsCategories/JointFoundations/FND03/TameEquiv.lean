import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DiagramEmbedding
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TameAxioms
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TameEquiv
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TameInclusion
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuedInterpret
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteRankDegree
import Mathlib.Data.ZMod.Basic
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option linter.style.haveILetI false
open FirstOrder FirstOrder.Language Cardinal
namespace JointFoundations.FND03.Valued
open ValuedSyntax Interpret RingTranslation
open private trivialDegree reduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteRankDegree
universe u
namespace TameEquiv
variable {K L : Type u} [Field K] [Field L] (p : ℕ) [Fact p.Prime]

lemma topGamma {F : Type*} [Field F] (g : Gamma (⊤ : ValuationSubring F)) : g = 0 := by
  obtain ⟨x,rfl⟩ := finiteValue_surjective _ g
  let a : (⊤ : ValuationSubring F) := ⟨x,ValuationSubring.mem_top _⟩
  have u : IsUnit a := ⟨⟨a,⟨↑x⁻¹,ValuationSubring.mem_top _⟩,
    Subtype.ext (Units.mul_inv x),Subtype.ext (Units.inv_mul x)⟩,rfl⟩
  exact Units.ext (((⊤ : ValuationSubring F).valuation_eq_one_iff a).mp u)

lemma topRank (F : Type*) [Field F] : valuationRank (⊤ : ValuationSubring F) = 0 := by
  haveI : Subsingleton (Gamma (⊤ : ValuationSubring F)) := by
    exact ⟨fun a b => (topGamma a).trans (topGamma b).symm⟩
  apply le_antisymm _ bot_le
  refine iSup_le fun n => iSup_le fun ⟨c,hc,_⟩ => ?_
  cases n with
  | zero => simp
  | succ n =>
    exact False.elim ((hc (show (0 : Fin (n+1+1)) < 1 by simp)).ne (Subsingleton.elim _ _))

lemma topHenselian (F : Type*) [Field F] : Henselian (⊤ : ValuationSubring F) := by
  let A : ValuationSubring F := ⊤
  intro q a ha _
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective a
  refine ⟨x,rfl,?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at ha
  apply A.subtype_injective
  apply (reduction (topRank F)).injective
  rw [map_zero,map_zero]
  change residue A (↑(q.eval x) : F) = 0
  rw [residue_integral]
  exact ha

lemma primeEmbedding (B : ValuationSubring L) [Algebra (ZMod p) L] :
    IsValuedEmbedding ⊤ B (algebraMap (ZMod p) L) := by
  apply extends_iff_comap.mpr
  apply top_unique
  intro x _
  rw [ValuationSubring.mem_comap, ← ZMod.natCast_zmod_val x, map_natCast]
  exact natCast_mem B _

lemma primeResidue (x : Residue (⊤ : ValuationSubring (ZMod p))) :
    ∃ n : ℕ, (n : Residue (⊤ : ValuationSubring (ZMod p))) = x := by
  obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective x
  refine ⟨y.val.val, ?_⟩
  rw [← map_natCast (IsLocalRing.residue (⊤ : ValuationSubring (ZMod p)))]
  exact congrArg _ (Subtype.ext (ZMod.natCast_zmod_val y.val))

lemma preservesEquiv {J : Language.{0,0}} {X Y : Type u} [J.Structure X] [J.Structure Y]
    {f : X → Y} (h : Preserves J f) : X ≅[J] Y :=
  (show X ↪ₑ[J] Y from ⟨f,fun {n} q x => (h n q x).symm⟩).elementarilyEquivalent

lemma residueChar (A : ValuationSubring K) [CharP K p] : CharP (Residue A) p := by
  have : CharP A p := ⟨fun n => by
    rw [← A.subtype_injective.eq_iff,map_natCast,map_zero,CharP.cast_eq_zero_iff K p]⟩
  exact CharP.of_ringHom_of_ne_zero (IsLocalRing.residue A) p (Fact.out : p.Prime).ne_zero

lemma necessary (A : ValuationSubring K) (B : ValuationSubring L) :
    letI := divStructure A
    letI := divStructure B
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    (K ≅[divLanguage] L) →
      (Gamma A ≅[orderedGroup] Gamma B) ∧ (Residue A ≅[pureRing] Residue B) :=
  (Interpret.transfer A B).1

lemma primeTorsionFree (B : ValuationSubring L) [Algebra (ZMod p) L] :
    Module.IsTorsionFree ℤ (Gamma B ⧸ (valueHom (primeEmbedding p B)).range) := by
  let f := valueHom (primeEmbedding p B)
  have e : f.range = ⊥ := by
    apply bot_unique
    rintro _ ⟨x,rfl⟩
    rw [topGamma x,map_zero]
    exact AddSubgroup.zero_mem _
  change Module.IsTorsionFree ℤ (Gamma B ⧸ f.range)
  rw [e]
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro n x hx
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (⊥ : AddSubgroup (Gamma B)) x
  rw [← map_zsmul] at hx
  have z : n • g = 0 := (QuotientAddGroup.eq_zero_iff _).mp hx
  exact (smul_eq_zero.mp z).imp_right fun h => by rw [h,map_zero]

/-- Once the target is saturated and the two elementary side maps have been
chosen, only the relative embedding property and the inclusion theorem are needed. -/
lemma liftToSaturated (rel : Laws.relativeEmbedding.{0,u,u,u}) (inc : Laws.tameInclusion.{u})
    (A : ValuationSubring K) (B : ValuationSubring L) [CharP K p] [CharP L p]
    (ha : Tame A) (hb : Tame B) (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ)
    (small : HasCardinalLT L κ) (sat : Sorted.Saturated (threeSorted A) κ)
    (σ : Gamma B →+ Gamma A) (τ : Residue B →+* Residue A) (mono : StrictMono σ) :
    letI := divStructure A
    letI := divStructure B
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    Preserves orderedGroup σ → Preserves pureRing τ → L ≅[divLanguage] K := by
  letI := divStructure A
  letI := divStructure B
  letI := orderedModel (Gamma A)
  letI := orderedModel (Gamma B)
  letI := pureModel (Residue A)
  letI := pureModel (Residue B)
  intro hσ hτ
  letI := (ZMod.castHom (dvd_refl p) K).toAlgebra
  letI := (ZMod.castHom (dvd_refl p) L).toAlgebra
  have := residueChar p A
  have := residueChar p B
  let P : ValuationSubring (ZMod p) := ⊤
  have : Finite (Residue P) :=
    Finite.of_surjective (IsLocalRing.residue P) IsLocalRing.residue_surjective
  obtain ⟨f,hf,hg,hr⟩ := rel (primeEmbedding p B) (primeEmbedding p A) p
    (topHenselian _) (trivialDegree (topRank _)) (PerfectField.ofFinite (K := Residue P))
    hb ha.1 (primeTorsionFree p B) κ hk small sat σ τ mono
    (by
      intro g
      rw [topGamma g,(side_embeddings (primeEmbedding p B)).2.2.1,
        (side_embeddings (primeEmbedding p A)).2.2.1,map_zero])
    (by
      intro x
      obtain ⟨n,rfl⟩ := primeResidue p x
      rw [map_natCast,map_natCast,map_natCast])
  rw [← hg] at hσ
  rw [← hr] at hτ
  exact preservesEquiv (inc hf p hb ha hσ hτ).1

end TameEquiv

namespace TameEquiv
open Filter Sorted Interpret ValuedSyntax RingTranslation
variable {J : Language.{0,0}} {X Y : Type u} [J.Structure X] [J.Structure Y]
    [Nonempty Y]

lemma realizeFinite (h : X ≅[J] Y) (q : J.Formula X) (hq : q.Realize id) :
    ∃ f : X → Y, q.Realize f := by
  classical
  have ht : X ⊨ q.exClosure := (Formula.realize_exClosure q).mpr
    ⟨Subtype.val, (BoundedFormula.realize_restrictFreeVar (φ := q) (f := id) (v := Subtype.val) id (by simp)).mpr hq⟩
  obtain ⟨y,hy⟩ := (Formula.realize_exClosure q).mp ((elementarilyEquivalent_iff.mp h _).mp ht)
  let f := Function.extend (Subtype.val : q.freeVarFinset → X) y (fun _ => Classical.arbitrary Y)
  exact ⟨f,(BoundedFormula.realize_restrictFreeVar (φ := q) (f := id) (v := y) f (by
    intro j
    exact (Subtype.val_injective.extend_apply y _ j).symm)).mp hy⟩


/-- Realize the elementary diagram of X in the indicated sort. The guard
keeps the limiting tuple in the image even when the sort contains infinity. -/
lemma sideMapExists (h : X ≅[J] Y) {s : VFSort}
    {M : Model.{0,0,u} (signature false)} {e : Y → M.D s} {D : Side.View false J s}
    (act : Side.Acts D M e) {κ : Cardinal.{u}} (hs : Saturated M κ)
    (small : HasCardinalLT X κ) : ∃ f : X → Y, Preserves J f := by
  classical
  let T := {q : J.Formula X // q.Realize id}
  have ex (i : Finset T) : ∃ f : X → Y, ∀ q : T, q ∈ i → q.val.Realize f := by
    obtain ⟨f,hf⟩ := realizeFinite h (Formula.iInf (fun j : i => j.val.val))
      (Formula.realize_iInf.mpr fun j => j.val.property)
    exact ⟨f,fun q hq => Formula.realize_iInf.mp hf ⟨q,hq⟩⟩
  choose f hf using ex
  let U : Ultrafilter (Finset T) := Ultrafilter.of atTop
  let a : Assignment M (fun _ : Empty => s) := fun j => j.elim
  have sz : HasCardinalLT (X ⊕ Empty) κ :=
    small.of_surjective Sum.inl (by rintro (x|x); exact ⟨x,rfl⟩; exact x.elim)
  obtain ⟨b,hb⟩ := saturatedTuple (s := s) hs sz a U (fun i x => e (f i x))
  have pass {n : ℕ} (p : Sorted.Formula (signature false) (fun _ : Fin n => s))
      (x : Fin n → X) (hp : ∀ᶠ i in U.toFilter, Holds M p (fun j => e (f i (x j)))) :
      Holds M p (fun j => b (x j)) := by
    let r : Ren (L := signature false) (fun _ : Fin n => s)
        (tupleSort (L := signature false) (fun _ : Empty => s) X s) :=
      ⟨fun j => Sum.inl (x j), fun _ => rfl⟩
    exact (reindex_holds r p _ (tuple M _ s a b) (fun _ => HEq.rfl)).mp
      (hb _ (hp.mono fun i hi => (reindex_holds r p _ _ (fun _ => HEq.rfl)).mpr hi))
  have inside (x : X) : ∃ y, b x = e y := by
    apply (act.image _).mp
    let t : Side.ST false (Side.ctx false (fun _ : Fin 1 => s) []) s :=
      .var (Sum.inl 0)
    have aux (z : M.D s) : Holds M (Side.guard D t) (fun _ => z) ↔ Side.Inside D M z :=
      Side.guard_iff _ _ _
    exact (aux _).mp (pass _ (fun _ => x) (Eventually.of_forall fun i =>
      (aux _).mpr ((act.image _).mpr ⟨_,rfl⟩)))
  choose g hg using inside
  have pos {n : ℕ} (p : J.Formula (Fin n)) (x : Fin n → X) (hp : p.Realize x) :
      p.Realize (g ∘ x) := by
    let q : T := ⟨p.relabel x,Formula.realize_relabel.mpr hp⟩
    apply (Side.lift_iff act p _).mp
    simp only [Function.comp_apply,← hg]
    apply pass
    exact (eventual_mem q).mono fun i hi =>
      (Side.lift_iff act p (f i ∘ x)).mpr (Formula.realize_relabel.mp (hf i q hi))
  refine ⟨g,fun n p x => ⟨pos p x,fun he => ?_⟩⟩
  by_contra hn
  exact (Formula.realize_not.mp (pos p.not x (Formula.realize_not.mpr hn))) he
section Bundled
variable {K L : Type u} [Field K] [Field L] (A : ValuationSubring K) (B : ValuationSubring L)
    {κ : Cardinal.{u}}

lemma groupSide (hs : Saturated (threeSorted A) κ) (sm : HasCardinalLT (Gamma B) κ) :
    letI := orderedModel (Gamma A)
    letI := orderedModel (Gamma B)
    (Gamma B ≅[orderedGroup] Gamma A) →
      ∃ σ : Gamma B →+ Gamma A, StrictMono σ ∧ Preserves orderedGroup σ := by
  letI := orderedModel (Gamma A)
  letI := orderedModel (Gamma B)
  intro h
  obtain ⟨f,hf⟩ := sideMapExists h (Side.vgActs A (flag := false) (fun h => nomatch h)) hs sm
  let g : Gamma B ↪ₑ[orderedGroup] Gamma A := ⟨f,fun {n} p x => (hf n p x).symm⟩
  let σ : Gamma B →+ Gamma A := AddMonoidHom.mk' f
    (fun x y => g.map_fun GroupOp.add ![x,y])
  have le (x y : Gamma B) : σ x ≤ σ y ↔ x ≤ y := g.map_rel Binary.symbol ![x,y]
  exact ⟨σ,fun x y lt => lt_of_le_not_ge ((le x y).mpr lt.le)
    (fun h => lt.not_ge ((le y x).mp h)),hf⟩

lemma residueSide (hs : Saturated (threeSorted A) κ) (sm : HasCardinalLT (Residue B) κ) :
    letI := pureModel (Residue A)
    letI := pureModel (Residue B)
    (Residue B ≅[pureRing] Residue A) →
      ∃ τ : Residue B →+* Residue A, Preserves pureRing τ := by
  letI := pureModel (Residue A)
  letI := pureModel (Residue B)
  intro h
  obtain ⟨f,hf⟩ := sideMapExists h (Side.rfActs A (flag := false) (fun h => nomatch h)) hs sm
  let g : Residue B ↪ₑ[pureRing] Residue A := ⟨f,fun {n} p x => (hf n p x).symm⟩
  exact ⟨{ toFun := f
           map_one' := g.map_fun ringFunc.one Fin.elim0
           map_zero' := g.map_fun ringFunc.zero Fin.elim0
           map_add' := fun x y => g.map_fun ringFunc.add ![x,y]
           map_mul' := fun x y => g.map_fun ringFunc.mul ![x,y] },hf⟩
end Bundled
open private consMap from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SortedLogic
section Transport
variable {S : Signature.{0,0}} {M N : Model.{0,0,u} S} (f : Sorted.Map M N)
  (h : Embeds f) (onto : ∀ s, Function.Surjective (f s))
include h onto

lemma isoElementary : Elementary f := by
  have aux {Γ} (p : BFormula S (fun x : Element M => x.1) Γ) (y : Bound M Γ) :
      Sorted.Satisfies M (names M) p y ↔
      Sorted.Satisfies N (fun x : Element M => f x.1 x.2) p (fun j => f _ (y j)) := by
    induction p with
    | bot => rfl
    | eq t r => exact embeds_qf f h _ (.eq t r) trivial y
    | rel R t => exact embeds_qf f h _ (.rel R t) trivial y
    | imp _ _ ih ik => exact imp_congr (ih y) (ik y)
    | ex s p ih =>
      rw [Sorted.Satisfies,Sorted.Satisfies,(onto s).exists]
      refine exists_congr fun b => ?_
      rw [consMap]
      exact ih _
  intro p
  unfold Holds
  refine (aux p _).trans ?_
  apply iff_of_eq
  congr 1
  funext i
  exact i.elim0

lemma isoSaturated {κ : Cardinal.{u}} (hs : Saturated N κ) : Saturated M κ := by
  intro A ha s p hp
  let τ := fun x : A => x.val.1
  let a : Assignment M τ := fun x => x.val.2
  let b : Assignment N τ := fun x => f _ (a x)
  obtain ⟨x,hx⟩ := Sorted.finiteWitness hp.1
  let U := Ultrafilter.of (atTop : Filter (Finset p))
  obtain ⟨y,hy⟩ := sortedLimitVars hs b ha U (s := s) (fun i => f s (x i))
  obtain ⟨z,rfl⟩ := onto s y
  have step (t : M.D s) : Agree (push M a t) (push N b (f s t)) := by
    have eq : push N b (f s t) = fun j => f _ (push M a t j) := by
      funext j
      cases j <;> rfl
    rw [eq]
    exact elementary_apply f (isoElementary f h onto) _
  exact ⟨z,fun φ hφ => (step z φ).mpr ((hy φ).mpr
    ((hx φ hφ).mono fun i hi => (step (x i) φ).mp hi))⟩
end Transport
section Translation
open Side VFSort
variable {K : Type u} [Field K] (A : ValuationSubring K)
    {W : Type} {τ : W → VFSort} {Γ : List VFSort} {n : ℕ} {V : Type}

def fieldTerm (x : V → ST false τ field) : divLanguage.Term V → ST false τ field
  | .var j => x j
  | .func f t => .app (.vf f) (fun j => fieldTerm x (t j))

lemma fieldEval (x : V → ST false τ field) (a : Assignment (threeSorted A) τ)
    (v : V → K) (hx : ∀ j, eval (threeSorted A) a (x j) = v j) (t : divLanguage.Term V) :
    letI := divStructure A
    eval (threeSorted A) a (fieldTerm x t) = t.realize v := by
  letI := divStructure A
  induction t with
  | var j => exact hx j
  | func f t ih =>
    simp only [fieldTerm,eval,ih,Term.realize_func]
    rfl

def valTerm (t : ST false τ field) : ST false τ group := .app .val (fun _ => t)

def divTr {τ : Empty → VFSort} : ∀ {n}, divLanguage.BoundedFormula Empty n → ∀ {Γ},
    (Empty ⊕ Fin n → ST false (ctx false τ Γ) field) → SF false τ Γ
  | _, .falsum, _, _ => .bot
  | _, .equal t r, _, x => .eq (fieldTerm x t) (fieldTerm x r)
  | _, .rel r t, _, x => by
      change Binary _ at r
      cases r
      exact .rel .le (fun j => valTerm (fieldTerm x (t j)))
  | _, .imp p q, _, x => .imp (divTr p x) (divTr q x)
  | _, .all p, _, x => .all field (divTr p (more x))

lemma divTr_iff {τ : Empty → VFSort} (p : divLanguage.BoundedFormula Empty n)
    (x : Empty ⊕ Fin n → ST false (ctx false τ Γ) field)
    (a : Assignment (threeSorted A) τ) (b : Bound (threeSorted A) Γ) (w : Fin n → K)
    (hx : ∀ j, eval (threeSorted A) (env (threeSorted A) a b) (x j) = Sum.elim default w j) :
    letI := divStructure A
    Sorted.Satisfies (threeSorted A) a (divTr p x) b ↔ p.Realize default w := by
  letI := divStructure A
  induction p generalizing Γ with
  | falsum => rfl
  | equal t r =>
    rw [divTr,Sorted.Satisfies,fieldEval A _ _ _ hx,fieldEval A _ _ _ hx]
    rfl
  | rel r t =>
    change Binary _ at r
    cases r
    change Sorted.Satisfies (threeSorted A) a (.rel Rel.le (fun j => valTerm (fieldTerm x (t j)))) b ↔ _
    simp only [Sorted.Satisfies,valTerm,eval,fieldEval A _ _ _ hx]
    exact (divides_iff_value_le A _ _).symm
  | imp p q ip iq => exact imp_congr (ip x b w hx) (iq x b w hx)
  | all p ih =>
    rw [divTr,sat_all,BoundedFormula.realize_all]
    refine forall_congr' fun y => ih _ _ _ ?_
    have he : (up (flag := false) τ Γ field).OK (env (threeSorted A) a b)
        (env (threeSorted A) a (cons (threeSorted A) y b)) := shift_env a b y
    rintro (j|j)
    · exact j.elim
    · cases j using Fin.lastCases
      · erw [more,Sum.elim_inr,Fin.lastCases_last,Sum.elim_inr,Fin.snoc_last]; rfl
      · erw [more,Sum.elim_inr,Fin.lastCases_castSucc,Sum.elim_inr,Fin.snoc_castSucc,Ren.eval he]
        exact hx (.inr _)

def divSentence (p : divLanguage.Sentence) : Sorted.Sentence (signature false) :=
  divTr p (Sum.elim (fun j => j.elim) Fin.elim0)

lemma divSentence_iff (p : divLanguage.Sentence) :
    letI := divStructure A
    Holds (threeSorted A) (divSentence p) (fun j => j.elim) ↔ K ⊨ p := by
  apply divTr_iff
  rintro (j|j)
  · exact j.elim
  · exact j.elim0
end Translation
section Extension
open TameScheme
variable {K L : Type u} [Field K] [Field L] (A : ValuationSubring K) (B : ValuationSubring L)

lemma characteristic (p : ℕ) [CharP K p] :
    letI := divStructure A
    letI := divStructure B
    (K ≅[divLanguage] L) → CharP L p := by
  letI := divStructure A
  letI := divStructure B
  intro h
  constructor
  intro n
  let q : divLanguage.Sentence := (natTerm n).equal (natTerm 0)
  have e := elementarilyEquivalent_iff.mp h q
  simp only [q,Sentence.Realize,Formula.realize_equal] at e
  rw [nat_eval A,nat_eval A,nat_eval B,nat_eval B,Nat.cast_zero,Nat.cast_zero] at e
  exact e.symm.trans (CharP.cast_eq_zero_iff K p n)

/-- Recover a valued field from a saturated extension of the sorted model.
The translation of division sentences transfers the tame axioms. -/
lemma satEquivalent (h : Tame A) (κ : Cardinal.{u}) (hk : ℵ₀ ≤ κ) :
    ∃ (F : Type u) (_ : Field F) (C : ValuationSubring F), Tame C ∧
      Saturated (threeSorted C) κ ∧
      (letI := divStructure A
       letI := divStructure C
       K ≅[divLanguage] F) := by
  obtain ⟨N,f,hf,hs⟩ := satExtension (threeSorted A) κ hk
  have agree (q : Sorted.Sentence (signature false)) :
      Holds (threeSorted A) q (fun j => j.elim) ↔ Holds N q (fun j => j.elim) := by
    refine (elementary_apply f hf (τ := fun j : Empty => j.elim) (fun j => j.elim) q).trans ?_
    apply iff_of_eq
    congr 1
    funext i
    exact i.elim
  have hm : Models N (SortedVF.common.{u} false) :=
    fun q hq => (agree q).mp (hq A (fun h => nomatch h))
  obtain ⟨fld,hr⟩ := SortedVF.getField N hm
  obtain ⟨C,⟨d⟩⟩ := SortedVF.getData N hm hr
  have iso : ∃ g : Sorted.Map (threeSorted C) N, Embeds g ∧ ∀ s, Function.Surjective (g s) := by
    have e : threeSorted C = structureOf C d.angular := by
      exact congrArg (structureOf C (flag := false)) (show (fun h => nomatch h) = d.angular by funext j; nomatch j)
    rw [e]
    exact ⟨d.maps,d.embeds,fun s => (d.bijective s).2⟩
  obtain ⟨g,hg,surj⟩ := iso
  letI := divStructure A
  letI := divStructure C
  have eq : K ≅[divLanguage] SortedVF.Kf N := by
    apply elementarilyEquivalent_iff.mpr
    intro q
    exact (divSentence_iff A q).symm.trans ((agree _).trans
      ((SortedVF.iso_truth g hg surj _).symm.trans (divSentence_iff C q)))
  refine ⟨_,fld,C,?_,isoSaturated g hg surj hs,eq⟩
  obtain ⟨T,ht⟩ := tame_axioms.{u}
  apply (ht C).mp
  constructor
  intro q hq
  exact (elementarilyEquivalent_iff.mp eq q).mp (((ht A).mpr h).realize_of_mem q hq)
end Extension

/-- Reduction to the two distinct inputs used in the proof of FND03-D06-04.
The relative embedding step constructs the map to which inclusion applies. -/
theorem ofRelativeEmbedding (inc : Laws.tameInclusion.{u})
    (rel : Laws.relativeEmbedding.{0,u,u,u}) : Laws.tameEquiv.{u} := by
  intro K L _ _ A B p _ _ _ ha hb
  letI := divStructure A
  letI := divStructure B
  letI := orderedModel (Gamma A)
  letI := orderedModel (Gamma B)
  letI := pureModel (Residue A)
  letI := pureModel (Residue B)
  refine ⟨necessary A B, ?_⟩
  rintro ⟨hg,hr⟩
  let κ : Cardinal.{u} := Order.succ (max (#L) ℵ₀)
  have hk : ℵ₀ ≤ κ := le_trans (le_max_right _ _) (Order.lt_succ _).le
  have small : HasCardinalLT L κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).mpr ((le_max_left _ _).trans_lt (Order.lt_succ _))
  obtain ⟨F,inst,C,hc,hs,eq⟩ := satEquivalent A ha κ hk
  letI := divStructure C
  letI := orderedModel (Gamma C)
  letI := pureModel (Residue C)
  have := characteristic A C p eq
  obtain ⟨eg,er⟩ := necessary A C eq
  have sg : HasCardinalLT (Gamma B) κ :=
    (small.of_injective (fun x : Lˣ => (x : L)) Units.val_injective).of_surjective
      _ (finiteValue_surjective B)
  have sr : HasCardinalLT (Residue B) κ := small.of_surjective _ (residue_surj B)
  obtain ⟨σ,hm,hσ⟩ := groupSide C B hs sg (hg.symm.trans eg)
  obtain ⟨τ,hτ⟩ := residueSide C B hs sr (hr.symm.trans er)
  exact eq.trans (liftToSaturated p rel inc C B hc hb κ hk small hs σ τ hm hσ hτ).symm

end TameEquiv

/-- Equal positive characteristic tame fields are classified up to elementary
equivalence by their pure value groups and residue fields. -/
theorem tameEquiv : Laws.tameEquiv.{u} :=
  TameEquiv.ofRelativeEmbedding tameInclusion relativeEmbedding

end JointFoundations.FND03.Valued
