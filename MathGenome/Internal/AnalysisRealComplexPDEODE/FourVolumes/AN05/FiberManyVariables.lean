import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiberManyVariables
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiberOneVariable
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import Mathlib.Algebra.Polynomial.Eval.Degree

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.FiberOneVariable
noncomputable section
open Filter Topology TopologicalSpace Polynomial
open scoped Classical
namespace FourVolumes.AN05.FiberManyVariables
open FiniteSheaf
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false
variable {d r : ℕ}

private def Near {ι : Type} (x : Cn d) (c : ι → Cn d → ℂ) : Prop :=
  ∃ V : Opens (Cn d), x ∈ V ∧ ∀ a, DifferentiableOn ℂ (c a) V

private def poly (B : Box d r) (c : Powers B → Cn d → ℂ) (z : Cn (d+r)) :=
  ∑ a, c a (base z) * ∏ i, trans z i ^ (a i).val

private def Hit (B : Box d r) (z : Cn (d+r)) (f : Cn (d+r) → ℂ) (t : Q B z) :=
  ∃ g : germRing z, g.val = (f : Germ (𝓝 z) ℂ) ∧ Ideal.Quotient.mk _ g = t

private lemma bd : Differentiable ℂ (@base d r) := by unfold base; fun_prop

private lemma polyGerm (B : Box d r) (b : Cn (d+r)) (c : Powers B → Cn d → ℂ)
    (hc : Near (base b) c) :
    ∃ g : germRing b, g.val = (poly B c : Germ (𝓝 b) ℂ) := by
  obtain ⟨V,hv,h⟩ := hc
  have o := V.isOpen.preimage (@bd d r).continuous
  refine ⟨ambientGerm _ o ((holomorphicIff o).mpr ?_) b hv,rfl⟩
  unfold poly
  apply DifferentiableOn.fun_sum
  intro a _
  apply ((h a).comp bd.differentiableOn (fun _ h => h)).mul
  generalize (Finset.univ : Finset (Fin r)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact DifferentiableOn.mul (by unfold FiniteSheaf.trans; fun_prop) ih

private lemma eqGerm (B : Box d r) (b : Cn (d+r)) (hb : base b ∈ B.D) (i : Fin r) :
    ∃ g : germRing b, g.val = (eqn B i : Germ (𝓝 b) ℂ) := by
  have o := B.D.isOpen.preimage (@bd d r).continuous
  refine ⟨ambientGerm _ o ((holomorphicIff o).mpr ?_) b hb,rfl⟩
  refine DifferentiableOn.congr
    (f := fun z => ∑ j ∈ Finset.range (B.deg i + 1),
      (B.W i (base z)).coeff j * (trans z i)^j) ?_ ?_
  · apply DifferentiableOn.fun_sum
    intro j _
    exact ((powerDifferentiable (B.holo i j)).comp bd.differentiableOn
      (fun _ h => h)).mul (by unfold FiniteSheaf.trans; fun_prop)
  · intro z hz
    rw [eqn, eval_eq_sum_range, B.degree i _ hz]

section step
variable (B : Box d (r+1))
private def pre : Box d r where
  D := B.D
  radius := ⟨fun i => B.radius.val i.castSucc, fun i => B.radius.property i.castSucc⟩
  W i := B.W i.castSucc
  deg i := B.deg i.castSucc
  monic i := B.monic i.castSucc
  degree i := B.degree i.castSucc
  holo i := B.holo i.castSucc
  inside i := B.inside i.castSucc

private abbrev Last := Fin (B.deg (Fin.last r))
private def splitP : Last B × Powers (pre B) ≃ Powers B :=
  Fin.snocEquiv (fun i => Fin (B.deg i))

private def slice (c : Powers B → Cn d → ℂ) (j : Last B) (a : Powers (pre B)) :=
  c (splitP B (j,a))

private lemma splitPoly (c : Powers B → Cn d → ℂ) :
    poly B c = fun z => ∑ j : Last B, poly (pre B) (slice B c j) (Fin.init z) *
      z (Fin.last (d+r)) ^ j.val := by
  funext z
  unfold poly
  rw [← Equiv.sum_comp (splitP B), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fin.prod_univ_castSucc, mul_assoc]
  have hs : splitP B (j,a) = Fin.snoc (α := fun i => Fin (B.deg i)) a j := rfl
  simp only [hs, Fin.snoc_castSucc, Fin.snoc_last, FiniteSheaf.trans,
    Fin.natAdd_last, Fin.natAdd_castSucc]
  rfl

open FiberOneVariable (point)
private lemma bp (b : Cn (d+r)) (a : ℂ) :
    @base d (r+1) (point b a) = @base d r b :=
  by funext i; unfold base point; rw [Fin.snoc_castAdd]

private lemma lastData (b : Cn (d+r)) (hb : @base d r b ∈ B.D)
    (hp : ∀ i, 0 < B.deg i) :
    FiberOneVariable.Data ((@base d r) ⁻¹' B.D) b (B.W (Fin.last r) ∘ base)
      (B.deg (Fin.last r)) where
  op := B.D.isOpen.preimage bd.continuous
  mem := hb
  pos := hp _
  deg _ h := ⟨B.monic _ _ h,B.degree _ _ h⟩
  holo j := (holomorphicIff (B.D.isOpen.preimage bd.continuous)).mpr
    ((powerDifferentiable (B.holo _ j)).comp bd.differentiableOn (fun _ h => h))


private lemma ideals (rep : FiberOneVariable.representatives)
    (b : Cn (d+r)) (hb : @base d r b ∈ B.D) (hp : ∀ i, 0 < B.deg i) (a : ℂ) :
    idealAt B (point b a) =
      FiberOneVariable.idealAt (lastData B b hb hp) (idealAt (pre B) b) a := by
  have e : (FiberOneVariable.equation (lastData B b hb hp) a).val =
      (eqn B (Fin.last r) : Germ (𝓝 (point b a)) ℂ) := by
    rw [(rep b a).2.2]
    rfl
  have p (i : Fin r) (g : germRing b)
      (hg : g.val = (eqn (pre B) i : Germ (𝓝 b) ℂ)) :
      (FiberOneVariable.pull b a g).val =
        (eqn B i.castSucc : Germ (𝓝 (point b a)) ℂ) := by
    rw [(rep b a).1 g _ hg]
    rfl
  unfold FiberOneVariable.idealAt idealAt
  rw [Ideal.map_span, ← Ideal.span_union]
  congr 1
  ext g
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inl (Subtype.ext (hi.trans e.symm))
    | cast i =>
      obtain ⟨u,hu⟩ := eqGerm (pre B) b hb i
      exact Or.inr ⟨u,⟨i,hu⟩,Subtype.ext ((p i u hu).trans hi.symm)⟩
  · rintro (h | ⟨u,⟨i,hu⟩,rfl⟩)
    · rw [Set.mem_singleton_iff] at h
      exact ⟨Fin.last r,h.symm ▸ e⟩
    · exact ⟨i.castSucc,p i u hu⟩

private lemma evalGerm (rep : FiberOneVariable.representatives)
    (b : Cn (d+r)) (a : ℂ) (c : Powers B → Cn d → ℂ)
    (g : Last B → germRing b)
    (hg : ∀ j, (g j).val = (poly (pre B) (slice B c j) : Germ (𝓝 b) ℂ)) :
    (∑ j, FiberOneVariable.pull b a (g j) * FiberOneVariable.coord b a ^ j.val :
      germRing (point b a)).val = (poly B c : Germ (𝓝 (point b a)) ℂ) := by
  let f (j : Last B) (z : Cn (d+r+1)) := poly (pre B) (slice B c j) (Fin.init z)
  let l (z : Cn (d+r+1)) := z (Fin.last (d+r))
  have he : poly B c = ∑ j, f j * l ^ j.val := by
    rw [splitPoly]
    funext z
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,f,l]
  rw [he]
  change (germRing (point b a)).subtype _ = Germ.coeRingHom _ _
  simp only [map_sum,map_mul,map_pow]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg₂ (· * ·) ((rep b a).1 (g j) _ (hg j))
    (congrArg (· ^ j.val) (rep b a).2.1)

private lemma hit_iff (A : Box d r) (z : Cn (d+r)) (f : Cn (d+r) → ℂ)
    (g : germRing z) (hg : g.val = (f : Germ (𝓝 z) ℂ)) (t : Q A z) :
    Hit A z f t ↔ Ideal.Quotient.mk _ g = t := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (hg.trans hu.symm))
  · exact fun h => ⟨g,hg,h⟩

private lemma divide (rep : FiberOneVariable.representatives)
    (divi : FiberOneVariable.simultaneousDivision)
    (hp : ∀ i, 0 < B.deg i) (t : ∀ z, Q B z)
    (b : Cn (d+r)) (hb : @base d r b ∈ B.D) :
    ∃ u : Last B → Q (pre B) b, ∀ c, Near (@base d r b) c →
      ((∀ a : ℂ, (B.W (Fin.last r) (base b)).IsRoot a →
        Hit B (point b a) (poly B c) (t _)) ↔
      ∀ j, Hit (pre B) b (poly (pre B) (slice B c j)) (u j)) := by
  let h := lastData B b hb hp
  let J := idealAt (pre B) b
  let R := (B.W (Fin.last r) (base b)).roots.toFinset
  let E (a : ℂ) := Ideal.quotEquivOfEq (ideals B rep b hb hp a)
  obtain ⟨u,hu⟩ := (divi h J).surjective (fun a => E a.val (t _))
  refine ⟨u,?_⟩
  intro c hc
  obtain ⟨V,hv,H⟩ := hc
  choose g hg using fun j => polyGerm (pre B) b (slice B c j)
    ⟨V,hv,fun a => H (splitP B (j,a))⟩
  let v : Last B → Q (pre B) b := fun j => Ideal.Quotient.mk J (g j)
  have root (a : ℂ) : a ∈ R ↔ (B.W (Fin.last r) (base b)).IsRoot a :=
    Multiset.mem_toFinset.trans (mem_roots (B.monic _ _ hb).ne_zero)
  have key (a : R) : Hit B (point b a.val) (poly B c) (t _) ↔
      FiberOneVariable.evaluate h J v a = E a.val (t _) := by
    rw [hit_iff B _ _ _ (evalGerm B rep b a.val c g hg), ← (E a.val).injective.eq_iff]
    unfold E
    rw [Ideal.quotEquivOfEq_mk,map_sum]
    simp only [map_mul,map_pow,FiberOneVariable.evaluate]
    rfl
  have eq : (∀ j, Hit (pre B) b (poly (pre B) (slice B c j)) (u j)) ↔ v = u :=
    (forall_congr' fun j => hit_iff _ _ _ _ (hg j) _).trans funext_iff.symm
  rw [eq, ← (divi h J).injective.eq_iff,hu]
  constructor
  · intro H
    exact funext fun a => (key a).mp (H a.val ((root _).mp a.property))
  · intro H a ha
    exact (key ⟨a,(root a).mpr ha⟩).mpr (congrFun H _)

end step
open FiberOneVariable (point)

private def Good (B : Box d r) (x : Cn d) (t : ∀ z, Q B z)
    (c : Powers B → Cn d → ℂ) : Prop :=
  Near x c ∧ ∀ z, base z = x → (∀ i, eqn B i z = 0) → Hit B z (poly B c) (t z)

private lemma reduce (B : Box d (r+1)) (rep : FiberOneVariable.representatives)
    (divi : FiberOneVariable.simultaneousDivision)
    (hp : ∀ i, 0 < B.deg i) (x : Cn d) (hx : x ∈ B.D) (t : ∀ z, Q B z) :
    ∃ u : Last B → ∀ b, Q (pre B) b, ∀ c, Good B x t c ↔
      Near x c ∧ ∀ j, Good (pre B) x (u j) (slice B c j) := by
  choose v hv using fun b hb => divide B rep divi hp t b hb
  let u (j : Last B) (b : Cn (d+r)) : Q (pre B) b :=
    if h : @base d r b ∈ B.D then v b h j else 0
  have first (b : Cn (d+r)) (a : ℂ) (i : Fin r) :
      eqn B i.castSucc (point b a) = eqn (pre B) i b := by
    rw [eqn,bp,FiniteSheaf.trans,Fin.natAdd_castSucc,point,Fin.snoc_castSucc]
    rfl
  have last (b : Cn (d+r)) (a : ℂ) :
      eqn B (Fin.last r) (point b a) = (B.W (Fin.last r) (base b)).eval a := by
    rw [eqn,bp,FiniteSheaf.trans,Fin.natAdd_last,point]
    exact congrArg (fun z => (B.W (Fin.last r) (base b)).eval z)
      (Fin.snoc_last (α := fun _ : Fin (d+r+1) => ℂ) a b)
  refine ⟨u,fun c => ?_⟩
  constructor
  · rintro ⟨hc,H⟩
    refine ⟨hc,fun j => ⟨?_,?_⟩⟩
    · obtain ⟨V,hV,h⟩ := hc
      exact ⟨V,hV,fun a => h (splitP B (j,a))⟩
    intro b hb he
    have mem : base b ∈ B.D := hb.symm ▸ hx
    unfold u
    rw [dite_eq_left mem]
    apply (hv b mem c (hb.symm ▸ hc)).mp _ j
    intro a ha
    apply H _ ((bp b a).trans hb)
    intro i
    induction i using Fin.lastCases with
    | last => exact (last b a).trans ha
    | cast i => exact (first b a i).trans (he i)
  · rintro ⟨hc,H⟩
    refine ⟨hc,?_⟩
    intro z
    induction z using Fin.snocCases with
    | snoc b a =>
      intro hz he
      have hb := (bp b a).symm.trans hz
      have mem : base b ∈ B.D := hb.symm ▸ hx
      apply (hv b mem c (hb.symm ▸ hc)).mpr _ a
      · exact (last b a).symm.trans (he _)
      intro j
      have hj := (H j).2 b hb (fun i => (first b a i).symm.trans (he _))
      simpa only [u,dite_eq_left mem] using hj

private lemma basis (rep : FiberOneVariable.representatives)
    (divi : FiberOneVariable.simultaneousDivision)
    (B : Box d r) (hp : ∀ i, 0 < B.deg i) (x : Cn d) (hx : x ∈ B.D)
    (t : ∀ z, Q B z) :
    (∃ c, Good B x t c) ∧
    ∀ c c', Good B x t c → Good B x t c' → ∀ a, c a x = c' a x := by
  induction r with
  | zero =>
    have eb (y : Cn (d+0)) : @base d 0 y = y := funext fun i => congrArg y (Fin.ext rfl)
    let : Unique (Powers B) := Pi.uniqueOfIsEmpty _
    have ee (c : Powers B → Cn d → ℂ) : poly B c = c default := by
      funext y
      simp [poly,eb]
    constructor
    · obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective (t x)
      obtain ⟨f,⟨V,o,hv,hf⟩,h⟩ := g.property
      refine ⟨fun _ => f,⟨⟨V,o⟩,hv,fun _ => powerDifferentiable hf⟩,?_⟩
      intro z hz _
      rw [eb] at hz
      subst z
      exact ⟨g,by rw [ee]; exact h.symm,hg⟩
    · intro c b hc hb a
      obtain ⟨g,eg,hg⟩ := hc.2 x (eb _) (fun i => Fin.elim0 i)
      obtain ⟨l,el,hl⟩ := hb.2 x (eb _) (fun i => Fin.elim0 i)
      have eq := Ideal.Quotient.eq.mp (hg.trans hl.symm)
      have iz : idealAt B x = ⊥ := by simp [idealAt]
      rw [iz,Ideal.mem_bot,sub_eq_zero] at eq
      rw [ee,eq] at eg
      rw [ee] at el
      rw [Subsingleton.elim a default]
      exact (Germ.coe_eq.mp (eg.symm.trans el)).self_of_nhds
  | succ r ih =>
    obtain ⟨u,hu⟩ := reduce B rep divi hp x hx t
    have H := fun j => ih (pre B) (fun i => hp i.castSucc) hx (u j)
    constructor
    · choose f hf using fun j => (H j).1
      choose V hv hd using fun j => (hf j).1
      let c := fun a => Function.uncurry f ((splitP B).symm a)
      refine ⟨c,(hu c).mpr ⟨?_,?_⟩⟩
      · let S := ⋂ j, (V j : Set (Cn d))
        have o : IsOpen S := isOpen_iInter_of_finite fun j => (V j).isOpen
        refine ⟨⟨S,o⟩,Set.mem_iInter.mpr hv,fun a => ?_⟩
        exact (hd ((splitP B).symm a).1 ((splitP B).symm a).2).mono
          (Set.iInter_subset (fun j => (V j : Set (Cn d))) _)
      · intro j
        have e : slice B c j = f j := by
          funext a
          simp [slice,c]
        rw [e]
        exact hf j
    · intro c c' hc hc' a
      obtain ⟨⟨j,b⟩,rfl⟩ := (splitP B).surjective a
      exact (H j).2 _ _ (((hu c).mp hc).2 j) (((hu c').mp hc').2 j) b

theorem Proof.positiveFiber_conditional (rep : FiberOneVariable.representatives)
    (divi : FiberOneVariable.simultaneousDivision) : positiveFiber := by
  intro d r B _ hp U hU s _ x hx
  let t (z : Cn (d+r)) : Q B z := if hz : z ∈ locus B U then s ⟨z,hz⟩ else 0
  have eq (c) : Matches B s x c ↔ Good B x t c := by
    constructor
    · rintro ⟨hc,H⟩
      refine ⟨hc,?_⟩
      intro z hz he
      have mem : base z ∈ U := hz.symm ▸ hx
      have hl : z ∈ locus B U := by
        refine ⟨⟨hU mem,?_⟩,mem,he⟩
        intro i
        simpa using B.inside i _ (hU mem) (FiniteSheaf.trans z i) (he i)
      unfold t
      rw [dite_eq_left hl]
      exact H ⟨z,hl⟩ hz
    · rintro ⟨hc,H⟩
      refine ⟨hc,fun z hz => ?_⟩
      have h := H z.val hz z.property.2.2
      unfold t at h
      rw [dite_eq_left z.property] at h
      exact h
  obtain ⟨⟨c,hc⟩,uniq⟩ := basis rep divi B hp x (hU hx) t
  exact ⟨⟨c,(eq c).mpr hc⟩,fun a b ha hb => uniq a b ((eq a).mp ha) ((eq b).mp hb)⟩

end FourVolumes.AN05.FiberManyVariables

theorem _root_.«FourVolumes».«AN05».«FiberManyVariables».«Proof».«positiveFiber» : _root_.«FourVolumes».«AN05».«FiberManyVariables».«positiveFiber» :=
  @_root_.«FourVolumes».«AN05».«FiberManyVariables».«Proof».«positiveFiber_conditional» (@_root_.«FourVolumes».«AN05».«FiberOneVariable».«Proof».«representatives») (@_root_.«FourVolumes».«AN05».«FiberOneVariable».«Proof».«simultaneousDivision»)
