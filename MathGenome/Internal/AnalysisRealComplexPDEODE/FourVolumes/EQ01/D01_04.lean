import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MixedGerm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.D01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GermTransfer
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_04

noncomputable section
namespace FourVolumes.EQ01.D01_04
open Spatial.Spec Transverse.Spec Series.Spec D01_01.Spec Filter Topology
open scoped ContDiff Classical ENNReal
variable {n N m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma diagonal {u : Chart n → E} {x : Chart n} (h : AnalyticAt ℝ u x) (j : ℕ) :
    (D (T n))^[j] u x = iteratedFDeriv ℝ j u x (fun _ => T n) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    let L := ContinuousLinearMap.apply ℝ E (T n)
    rw [Function.iterate_succ_apply, ih (u := D (T n) u) ((L.analyticAt _).comp h.fderiv),
      iteratedFDeriv_succ_apply_right]
    change iteratedFDeriv ℝ j (L ∘ fderiv ℝ u) x _ = _
    rw [L.iteratedFDeriv_comp_left h.fderiv.contDiffAt le_rfl]
    rfl

/-- Recenter a single expansion at each nearby footpoint before summing along time. -/
lemma sums {u : Chart n → E} {p : Space n} (h : AnalyticAt ℝ u (p,0)) :
    ∀ᶠ y in 𝓝 (p,(0 : ℝ)), HasSum
      (fun j : ℕ => (y.2 ^ j / (j.factorial : ℝ)) • (D (T n))^[j] u (y.1,0)) (u y) := by
  obtain ⟨P,r,hP⟩ := h
  have small : ∀ᶠ y in 𝓝 (p,(0 : ℝ)),
      ‖y.2 • T n‖ₑ + ‖(y.1, (0 : ℝ)) - (p,0)‖ₑ < r := by
    apply ContinuousAt.eventually_lt _ continuousAt_const
    · simpa using hP.r_pos
    · fun_prop
  filter_upwards [small] with y hy
  have ha := hP.changeOrigin (y := (y.1,0) - (p,0)) (lt_of_le_of_lt le_add_self hy)
  rw [add_sub_cancel] at ha
  have hb := ha.hasSum (y := y.2 • T n) (by
    rw [Metric.mem_eball, edist_zero_right]
    exact lt_of_not_ge fun h => hy.not_ge (tsub_le_iff_right.mp h))
  rw [show (y.1, (0 : ℝ)) + y.2 • T n = y by ext <;> simp [T]] at hb
  refine hb.congr_fun (fun j => ?_)
  rw [diagonal ha.analyticAt,ha.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [div_mul_cancel₀ _ (by positivity)]
  symm
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using (P.changeOrigin ((y.1,0) - (p,0)) j).map_smul_univ
    (fun _ => y.2) (fun _ => T n)

abbrev ST (n : ℕ) := Option (Fin n) → ℝ
def S (n : ℕ) := EuclideanSpace.equiv (Fin n) ℝ
def A (n : ℕ) : ST n ≃L[ℝ] Chart n :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun y => ((S n).symm (fun i => y (some i)), y none)
    invFun := fun y i => i.elim y.2 (S n y.1)
    left_inv := by intro y; funext i; cases i <;> simp
    right_inv := by intro y; simp
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }

lemma axisA (i : Option (Fin n)) : A n (Pi.single i 1) = axis i := by
  change ((S n).symm (fun j => (((Pi.single i 1) : ST n)) (some j)), ((Pi.single i 1) : ST n) none) = _
  cases i with
  | none => simp [axis,T]; rfl
  | some i =>
    simp [axis,X,e,S,Pi.single_apply, Prod.ext_iff]
    ext j
    simp

lemma counts (w : List (Fin n)) : ∑ i : Fin n, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [List.count_cons,Finset.sum_add_distrib,ih,beq_iff_eq]

variable (B : E ≃L[ℝ] Vec N)
def encode (u : Chart n → E) (y : ST n) := B (u (A n y))
def wordD (w : Word n) (u : Chart n → E) := w.foldr (fun i v => D (axis i) v) u

/-- Transport a word of derivatives through the chart and the real component basis. -/
lemma transfer {u : Chart n → E} {y : ST n} (hu : AnalyticAt ℝ u (A n y))
    (j : Fin N) (w : Word n) :
    w.foldr partialAt (fun z => encode B u z j) =ᶠ[𝓝 y]
      (fun z => encode B (wordD w u) z j) ∧ AnalyticAt ℝ (wordD w u) (A n y) := by
  induction w with
  | nil => exact ⟨.rfl,hu⟩
  | cons i w ih =>
    let L := (ContinuousLinearMap.proj j : Vec N →L[ℝ] ℝ).comp B.toContinuousLinearMap
    let a := (A n).toContinuousLinearMap
    let f := wordD w u
    refine ⟨(GermTransfer.partialCongr ih.1 i).trans ?_,
      ((ContinuousLinearMap.apply ℝ E (axis i)).analyticAt _).comp ih.2.fderiv⟩
    filter_upwards [(a.continuous.tendsto y).eventually ih.2.eventually_analyticAt] with z hz
    unfold partialAt encode wordD D
    rw [show (@Pi.single _ (fun _ : Option (Fin n) => ℝ) _ (fun a b => Classical.propDecidable (a = b)) i 1 : ST n) = Pi.single i 1 by congr 1; exact Subsingleton.elim _ _]
    change fderiv ℝ (L ∘ f ∘ a) z (Pi.single i 1) =
      L (fderiv ℝ f (a z) (axis i))
    rw [fderiv_comp z L.differentiableAt (hz.differentiableAt.comp z a.differentiableAt),
      fderiv_comp z hz.differentiableAt a.differentiableAt, L.fderiv,a.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [show a (Pi.single i 1) = axis i from axisA i]

abbrev Q (N m : ℕ) : Fin N → ℕ := fun _ => m
def index (j : Fin N) (l : ℕ) (w : List (Fin n)) (hl : l < m) (hw : w.length + l ≤ m) :
    MixedJet n (Q N m) :=
  ⟨j, ⟨(⟨l,hl⟩,fun i => ⟨w.count i, Nat.lt_succ_of_le
    (List.count_le_length.trans (by change w.length ≤ m; omega))⟩),by simpa [counts,Q] using hw⟩⟩

lemma perm (j : Fin N) (l : ℕ) (w : List (Fin n)) (hl : l < m) (hw : w.length + l ≤ m) :
    (jetIndex (index j l w hl hw)).toMultiset.toList.Perm
      (w.map some ++ List.replicate l none) := by
  rw [List.perm_iff_count]
  intro i
  have aux {I : Type} [DecidableEq I] (a : I) (s : I →₀ ℕ) : s.toMultiset.toList.count a = s a := by
    rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have e := aux i (jetIndex (index j l w hl hw))
  refine Eq.trans (b := jetIndex (index j l w hl hw) i) ?_ ?_
  · have uniq {I : Type} (b c : BEq I) [@LawfulBEq I b] [@LawfulBEq I c] : b = c := by
      have h (d : BEq I) [@LawfulBEq I d] (x y : I) : d.beq x y = true ↔ x = y := beq_iff_eq
      have he : b.beq = c.beq := by
        funext x y; exact Bool.eq_iff_iff.mpr ((h b x y).trans (h c x y).symm)
      cases b; cases c; exact congrArg BEq.mk he
    convert e using 1; congr 1; apply uniq
  rw [List.count_append]
  cases i with
  | none =>
    rw [List.count_eq_zero_of_not_mem (by simp),zero_add,List.count_replicate_self]
    rfl
  | some k =>
    rw [List.count_map_of_injective _ _ (Option.some_injective _),
      List.count_replicate]; simp; rfl

omit [FiniteDimensional ℝ E] in
lemma wordEq (u : Chart n → E) (l : ℕ) (w : List (Fin n)) :
    wordD (w.map some ++ List.replicate l none) u =
    w.foldr (fun i v => D (X i) v) ((D (T n))^[l] u) := by
  simp only [wordD,List.foldr_append,List.foldr_map]
  suffices (List.replicate l (none : Option (Fin n))).foldr
      (fun i v => D (axis i) v) u = (D (T n))^[l] u by rw [this]; rfl
  induction l with
  | zero => rfl
  | succ l ih => rw [List.replicate_succ,List.foldr_cons,ih,Function.iterate_succ_apply']; rfl

omit [FiniteDimensional ℝ E] in
lemma encAna {y : ST n} {u : Chart n → E} (hu : AnalyticAt ℝ u (A n y)) (j : Fin N) :
    AnalyticAt ℝ (fun z => encode B u z j) y :=
  ((ContinuousLinearMap.proj j : Vec N →L[ℝ] ℝ).analyticAt _).comp
    ((B.analyticAt _).comp (hu.comp ((A n).analyticAt y)))

abbrev Args (n N m : ℕ) := Option (Fin n) ⊕ MixedJet n (Q N m) → ℝ
def base (z : Args n N m) := A n (fun i => z (.inl i))
def inputs (m : ℕ) (u : Chart n → E) (y : ST n) : Args n N m :=
  arguments (y none) (fun j => y (some j))
    (fun r => mixedPartial (jetIndex r) (fun z => encode B u z r.1) y)

omit [FiniteDimensional ℝ E] in
lemma baseEq (u : Chart n → E) (y : ST n) : base (inputs B m u y) = A n y := by
  unfold base
  congr 1
  funext i
  cases i <;> rfl

/-- An analytic function of the allowed jets that evaluates to the given operator. -/
def Represents (B : E ≃L[ℝ] Vec N) (m : ℕ) (p : Space n)
    (R : (Chart n → E) → Chart n → E) : Prop :=
  ∃ H : Args n N m → E,
    (∀ z, base z = (p,0) → ContDiffAt ℝ ω H z) ∧
    ∀ u y, AnalyticAt ℝ u (A n y) → H (inputs B m u y) = R u (A n y)

variable {p : Space n} {R U : (Chart n → E) → Chart n → E}
lemma atom (l : ℕ) (w : List (Fin n)) (hl : l < m) (hw : w.length + l ≤ m) :
    Represents B m p (fun u => w.foldr (fun i v => D (X i) v) ((D (T n))^[l] u)) := by
  let L : Args n N m →L[ℝ] Vec N := ContinuousLinearMap.pi
    (fun j => .proj (.inr (index j l w hl hw)))
  refine ⟨B.symm ∘ L,fun z _ => ((B.symm.analyticAt _).comp (L.analyticAt z)).contDiffAt,?_⟩
  intro u y hu
  apply B.injective
  rw [Function.comp_apply,B.apply_symm_apply]
  funext j
  have h := (GermTransfer.foldPerm (encAna B hu j) (perm j l w hl hw)).trans
    (transfer B hu j _).1
  rw [wordEq] at h
  exact h.eq_of_nhds

lemma baseSmooth (z : Args n N m) : ContDiffAt ℝ ω base z := by
  let L : Args n N m →L[ℝ] ST n := ContinuousLinearMap.pi fun i => .proj (.inl i)
  exact ((A n).analyticAt _ |>.comp (L.analyticAt z)).contDiffAt

omit [FiniteDimensional ℝ E] in
lemma source {f : Chart n → E} (hf : Reg ω (p,0) f) :
    Represents B m p (fun _ => f) := by
  refine ⟨f ∘ base,fun z hz => ContDiffAt.comp z ?_ (baseSmooth z),?_⟩
  · rw [hz]; exact hf.self_of_nhds
  · intros; rw [Function.comp_apply,baseEq]

variable {B}
omit [FiniteDimensional ℝ E] in
lemma plusRep (hr : Represents B m p R) (hu : Represents B m p U) :
    Represents B m p (fun u y => R u y + U u y) := by
  obtain ⟨H,h,e⟩ := hr
  obtain ⟨G,g,d⟩ := hu
  exact ⟨fun z => H z + G z,fun z hz => (h z hz).add (g z hz),
    fun u y a => congrArg₂ (· + ·) (e u y a) (d u y a)⟩

omit [FiniteDimensional ℝ E] in
lemma appRep {L : Chart n → E →L[ℝ] E} (hl : Reg ω (p,0) L) (hr : Represents B m p R) :
    Represents B m p (fun u y => L y (R u y)) := by
  obtain ⟨H,h,e⟩ := hr
  refine ⟨fun z => L (base z) (H z), fun z hz => ?_, fun u y a => ?_⟩
  · have ha : ContDiffAt ℝ ω L (base z) := hz.symm ▸ hl.self_of_nhds
    exact (ha.comp z (baseSmooth z)).clm_apply (h z hz)
  · simp only [baseEq,e u y a]

lemma realRep {M : ℕ} (B : Vec M ≃L[ℝ] Vec N) {s : Expr n M} (hs : Valid ω (p,0) m s) :
    Represents B m p (fun u y => eval u y s) := by
  induction s with
  | src f => exact source B (f := f) hs
  | atom l w => exact atom B l w hs.1 hs.2
  | add s t ih ik => exact plusRep (ih hs.1) (ik hs.2)
  | app L s ih => exact appRep (L := L) hs.1 (ih hs.2)

lemma complexRep {M : ℕ} (B : CVec M ≃L[ℝ] Vec N) {s : CExpr n M} (hs : CValid ω (p,0) m s) :
    Represents B m p (fun u y => Ceval u y s) := by
  induction s with
  | src f => exact source B (f := f) hs
  | atom l w => exact atom B l w hs.1 hs.2
  | add s t ih ik => exact plusRep (ih hs.1) (ik hs.2)
  | app L s ih =>
    let F := D01_01.ComplexJets.forget M
    have h : Reg ω (p,0) (F ∘ L) :=
      hs.1.mono fun y hy => (F.analyticAt _).contDiffAt.comp y hy
    exact appRep h (ih hs.2)

lemma normalEq {u : Chart n → E} {y : ST n} (hu : AnalyticAt ℝ u (A n y))
    (j : Fin N) (l : ℕ) :
    (partialAt none)^[l] (fun z => encode B u z j) y =
      B ((D (T n))^[l] u (A n y)) j := by
  have e := (transfer B hu j (List.replicate l none)).1.eq_of_nhds
  have hw : wordD (List.replicate l none) u = (D (T n))^[l] u :=
    wordEq u l []
  rw [hw] at e
  have rep (f : ST n → ℝ) : (List.replicate l none).foldr partialAt f =
      (partialAt none)^[l] f := by
    clear e hw
    induction l with
    | zero => rfl
    | succ l ih => rw [List.replicate_succ,List.foldr_cons,ih,Function.iterate_succ_apply']
  rw [rep] at e
  exact e

lemma origin (x : Space n) :
    A n (fun i : Option (Fin n) => i.elim 0 (S n x)) = (x,0) :=
  (A n).apply_symm_apply (x,0)

set_option maxHeartbeats 1200000 in
/-- Apply the mixed theorem in real coordinates and transport the data and PDE back. -/
lemma solve (hm : 1 ≤ m)
    (hr : Represents B m p R) (d : ℕ → Space n → E)
    (hd : ∀ l < m, Reg ω p (d l)) :
    ∃ u, AnalyticAt ℝ u (p,0) ∧
      (∀ l < m, d l =ᶠ[𝓝 p] tr ((D (T n))^[l] u)) ∧
      (D (T n))^[m] u =ᶠ[𝓝 (p,0)] R u := by
  obtain ⟨H,hH,eH⟩ := hr
  let g : MixedData n (Q N m) ℝ := fun j l x => B (d l.val ((S n).symm x)) j
  let F : MixedRhs n (Q N m) ℝ := B ∘ H
  let a := (A n).symm (p,0)
  have ha : MixedAnalytic (Q N m) (S n p) F g := by
    refine ⟨fun _ => hm,fun j l => ?_,(B.analyticAt _).comp (hH _ ?_).analyticAt⟩
    · have h : AnalyticAt ℝ (d l.val) ((S n).symm (S n p)) := by
        rw [ContinuousLinearEquiv.symm_apply_apply]
        exact (hd _ l.isLt).self_of_nhds.analyticAt
      exact ((ContinuousLinearMap.proj j : Vec N →L[ℝ] ℝ).analyticAt _).comp
        ((B.analyticAt _).comp (h.comp ((S n).symm.analyticAt _)))
    · exact origin p
  obtain ⟨v,⟨hv,hi,he⟩,_⟩ := MixedGerm.mixedGerm _ _ F g ha
  let u := B.symm ∘ v ∘ (A n).symm
  have hu : AnalyticAt ℝ u (p,0) :=
    (B.symm.analyticAt _).comp (hv.comp ((A n).symm.analyticAt _))
  have ev : v = encode B u := by
    funext y
    simp [encode,u]
  rw [ev] at hi he
  refine ⟨u,hu,?_,?_⟩
  · intro l hl
    filter_upwards [((S n).continuous.tendsto p).eventually hi,
      (Transverse.incl p).eventually hu.eventually_analyticAt] with x hx hux
    apply B.injective
    funext j
    have h := hx j ⟨l,hl⟩
    have hy : AnalyticAt ℝ u (A n (fun i : Option (Fin n) => i.elim 0 (S n x))) := by
      rw [origin]; exact hux
    have eq := (normalEq (B := B) hy j l).symm.trans h
    rw [origin] at eq
    simpa only [g,ContinuousLinearEquiv.symm_apply_apply,tr] using eq.symm
  · have ht : Tendsto (A n).symm (𝓝 (p,0)) (𝓝 a) := (A n).symm.continuous.tendsto _
    filter_upwards [ht.eventually he,hu.eventually_analyticAt] with x hx hux
    have hy : AnalyticAt ℝ u (A n ((A n).symm x)) := by simp [hux]
    apply B.injective
    funext j
    have eq := (normalEq (B := B) hy j m).symm.trans (hx j)
    change B _ j = B (H (inputs B m u ((A n).symm x))) j at eq
    rw [eH u _ hy,ContinuousLinearEquiv.apply_symm_apply] at eq
    exact eq

theorem result : Spec.resultType := by
  refine ⟨MixedGerm.mixedGerm,MixedGerm.holomorphicMixedGerm,?_,?_⟩
  · intro n N m hm p s d hs hd hf
    obtain ⟨u,hu,hi,he⟩ := solve hm (realRep (ContinuousLinearEquiv.refl ℝ _) hs) d hd
    have hreg : Reg ∞ (p,0) u := hu.eventually_analyticAt.mono fun _ h => h.contDiffAt
    have hform := D01_01.formalOfSolution (by simp) hs hreg he
    exact ⟨u,⟨hu,D01_01.unique (by simp) hs d (normal u) hi hf hform,sums hu⟩,he⟩
  · intro n N m hm p s d hs hd hf
    let B := (Module.finBasis ℝ (CVec N)).equivFun.toContinuousLinearEquiv
    obtain ⟨u,hu,hi,he⟩ := solve hm (complexRep B hs) d hd
    have hreg : Reg ∞ (p,0) u := hu.eventually_analyticAt.mono fun _ h => h.contDiffAt
    have hform := D01_01.ComplexJets.formalOfSolution (by simp) hs hreg he
    exact ⟨u,⟨hu,D01_01.ComplexJets.unique (by simp) hs d (Cnormal u) hi hf hform,sums hu⟩,he⟩

end FourVolumes.EQ01.D01_04
