import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RankPieces
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_IMPLICIT
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DimensionDrop
noncomputable section
open Set Filter Topology Module
universe u
namespace FourVolumes.AN05

/-- In particular each piece admits the compact exhaustion used for parameter estimates. -/
theorem RankPiece.sigmaCompact {n : ℕ} {R : RankTests n} {P : Set (Cn n)}
    (h : RankPiece R P) : SigmaCompactSpace P := by
  let := h.1.locallyCompactSpace
  infer_instance

namespace RP
variable {n m k : ℕ}

theorem patch : Expected.openRankPatch := by
  intro n Z hZ nz C hc cov hl
  let := hZ.locallyCompactSpace
  let := nz.to_subtype
  let := hc.to_subtype
  let A := fun P : C => (Subtype.val : Z → Cn n) ⁻¹' P.val
  have h : ⋃ P : C, closure (A P) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨P,hP,hx⟩ := cov x.property
    exact mem_iUnion.mpr ⟨⟨P,hP⟩,subset_closure hx⟩
  obtain ⟨P,x,hx⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) h
  obtain ⟨y,hy,ha⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  have hn : A P ∈ 𝓝 y := by
    have lc : IsLocallyClosed (A P) := (hl _ P.property).preimage continuous_subtype_val
    filter_upwards [isLocallyClosedAt_iff_closure_eventuallySubset.mp (lc.isLocallyClosedAt ha),
      mem_interior_iff_mem_nhds.mp hy] with z hz h using hz h
  obtain ⟨O,ho,op,yo⟩ := mem_nhds_iff.mp hn
  obtain ⟨W,ow,eq⟩ := isOpen_induced_iff.mp op
  refine ⟨P.val,P.property,W,ow,⟨y.val,show y ∈ Subtype.val ⁻¹' W from eq.symm ▸ yo,y.property⟩,?_⟩
  intro z hz
  exact ho (show (⟨z,hz.2⟩ : Z) ∈ O by rw [← eq]; exact hz.1)

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

lemma columns (A : Mat m n) (r : ℕ) (h : A.rank = r) :
    ∃ b : Fin r → Fin n, (A.submatrix id b).rank = r := by
  classical
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent ℂ (range A.col)
  let := hi.finite
  let := Fintype.ofFinite s
  have hc : Fintype.card s = r := by
    rw [← finrank_span_eq_card hi, Subtype.range_coe, he, ← Matrix.rank_eq_finrank_span_cols, h]
  let e := (Fintype.equivFinOfCardEq hc).symm
  choose b hb using fun i : Fin r => hs (e i).property
  refine ⟨b, ?_⟩
  have eq : (A.submatrix id b).col = Subtype.val ∘ e := funext hb
  rw [Matrix.rank_eq_finrank_span_cols, eq, finrank_span_eq_card (hi.comp e e.injective),
    Fintype.card_fin]

lemma minor (A : Mat m n) :
    ∃ (a : Fin A.rank → Fin m) (b : Fin A.rank → Fin n), (A.submatrix a b).det ≠ 0 := by
  obtain ⟨b,hb⟩ := columns A _ rfl
  obtain ⟨a,ha⟩ := columns (A.submatrix id b).transpose A.rank (by rw [Matrix.rank_transpose,hb])
  have hr : (A.submatrix a b).rank = A.rank := by
    rw [← Matrix.rank_transpose]; exact ha
  refine ⟨a,b,?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  change Function.Surjective (A.submatrix a b).mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  exact hr.trans ((finrank_pi ℂ).trans (Fintype.card_fin _)).symm

def Same (A B : Mat m n) :=
  ∀ k : ℕ, k ≤ m → ∀ (a : Fin k → Fin m) (b : Fin k → Fin n),
    ((A.submatrix a b).det = 0 ↔ (B.submatrix a b).det = 0)

lemma leRank {A B : Mat m n} (h : Same A B) : A.rank ≤ B.rank := by
  obtain ⟨a,b,hb⟩ := minor A
  have hh := Matrix.rank_of_det_ne_zero (mt (h _ A.rank_le_height a b).mpr hb)
  simpa only [hh, Fintype.card_fin] using B.rank_submatrix_le a b

lemma eqRank {A B : Mat m n} (h : Same A B) : A.rank = B.rank :=
  le_antisymm (leRank h) (leRank fun k hk a b => (h k hk a b).symm)

lemma detDiff {D : Set (Cn n)} (A : Cn n → Mat k k)
    (h : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) D) :
    DifferentiableOn ℂ (fun z => (A z).det) D := by
  simp only [Matrix.det_apply']
  apply DifferentiableOn.fun_sum
  intro σ _
  apply DifferentiableOn.mul (differentiableOn_const _)
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h _ _).mul ih

lemma partialDiff {D : Set (Cn n)} (o : IsOpen D) (f : Cn n → ℂ)
    (hf : DifferentiableOn ℂ f D) (j : Fin n) :
    DifferentiableOn ℂ (coordinateDeriv j f) D := by
  intro x hx
  obtain ⟨r,_,c,hc⟩ := (holomorphicIff o).mpr hf x hx
  have hn : polydisc x r ∈ 𝓝 x := by
    unfold polydisc
    simp only [ofPred_forall]
    exact Filter.iInter_mem.mpr fun j =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using r.property j)
  exact ((powerDifferentiable ((Power.base hc).step j).holo).differentiableAt hn).differentiableWithinAt

def jac (f : Cn n → Cn m) (x : Cn n) : Mat m n :=
  LinearMap.toMatrix' (fderiv ℂ f x).toLinearMap

lemma jacRank (f : Cn n → Cn m) (x : Cn n) :
    (jac f x).rank = finrank ℂ (fderiv ℂ f x).range := by
  change finrank ℂ (Matrix.toLin' (jac f x)).range = _
  rw [jac,Matrix.toLin'_toMatrix']

lemma jacDiff {D : Set (Cn n)} (o : IsOpen D) (f : Cn n → Cn m)
    (hf : DifferentiableOn ℂ f D) (i : Fin m) (j : Fin n) :
    DifferentiableOn ℂ (fun z => jac f z i j) D := by
  apply (partialDiff o _ (differentiableOn_pi.mp hf i) j).congr
  intro x hx
  exact (Power.coord (((ContinuousLinearMap.proj i : Cn m →L[ℂ] ℂ).hasFDerivAt).comp x
    (hf.differentiableAt (o.mem_nhds hx)).hasFDerivAt) j).symm

section Cover
variable {X Y : Type*} {Q : Set X → Prop} {g : Y → X} {s : Set Y} {p q : Y → Prop}

/-- Outside a countable family of already constructed pieces. -/
def Typical (Q : Set X → Prop) (g : Y → X) (s : Set Y) (p : Y → Prop) : Prop :=
  ∃ C : Set (Set X), C.Countable ∧ (∀ P ∈ C, Q P) ∧ ∀ x ∈ s, g x ∉ ⋃₀ C → p x

lemma Typical.mono (h : Typical Q g s p) (f : ∀ x ∈ s, p x → q x) : Typical Q g s q := by
  obtain ⟨C,hc,hq,h⟩ := h
  exact ⟨C,hc,hq,fun x hx hn => f x hx (h x hx hn)⟩

lemma Typical.both (h : Typical Q g s p) (j : Typical Q g s q) :
    Typical Q g s (fun x => p x ∧ q x) := by
  obtain ⟨C,hc,hq,h⟩ := h
  obtain ⟨B,hb,hr,j⟩ := j
  refine ⟨C ∪ B,hc.union hb,fun P hp => hp.elim (hq P) (hr P),?_⟩
  intro x hx hn
  rw [sUnion_union,mem_union,not_or] at hn
  exact ⟨h x hx hn.1,j x hx hn.2⟩

lemma allTyp {ι : Type*} [Countable ι] {p : ι → Y → Prop}
    (h : ∀ i, Typical Q g s (p i)) : Typical Q g s (fun x => ∀ i, p i x) := by
  choose C hc hq hp using h
  refine ⟨⋃ i, C i,countable_iUnion hc,?_,?_⟩
  · intro P hP
    obtain ⟨i,hi⟩ := mem_iUnion.mp hP
    exact hq i P hi
  · intro x hx hn i
    exact hp i x hx (fun e => hn (sUnion_mono (subset_iUnion C i) e))

lemma localTyp [TopologicalSpace Y] [SecondCountableTopology Y]
    (h : ∀ x ∈ s, ¬ p x → ∃ V ∈ 𝓝 x, Typical Q g (s ∩ V) p) :
    Typical Q g s p := by
  let T := {x | x ∈ s ∧ ¬ p x}
  choose V hv ht using fun x : T => h x x.property.1 x.property.2
  obtain ⟨t,ct,cv⟩ := (HereditarilyLindelofSpace.isLindelof T).elim_nhds_subcover'
    (fun x hx => V ⟨x,hx⟩) (fun x hx => hv ⟨x,hx⟩)
  let := ct.to_subtype
  have hh (i : t) : Typical Q g s (fun y => y ∈ V i.val → p y) := by
    obtain ⟨C,c,r,k⟩ := ht i.val
    exact ⟨C,c,r,fun y hy hn hy' => k y ⟨hy,hy'⟩ hn⟩
  apply (allTyp hh).mono
  intro y hy hy'
  by_contra he
  obtain ⟨i,hi,hv'⟩ := mem_iUnion₂.mp (cv (show y ∈ T from ⟨hy,he⟩))
  exact he (hy' ⟨i,hi⟩ hv')

lemma finishCover {Z : Set X} (h : Typical Q id Z (fun _ => False))
    (sub : ∀ P, Q P → P ⊆ Z) :
    ∃ C : Set (Set X), C.Countable ∧ ⋃₀ C = Z ∧ ∀ P ∈ C, Q P := by
  obtain ⟨C,c,r,k⟩ := h
  exact ⟨C,c,Subset.antisymm (sUnion_subset fun P hp => sub P (r P hp))
    (fun x hx => Classical.byContradiction (k x hx)),r⟩
end Cover

section Stability
variable {X : Type*} {Q : Set X → Prop} {g : Cn n → X} {s D : Set (Cn n)}

def NoSimple (Q : Set X → Prop) (g : Cn n → X) (s D : Set (Cn n)) :=
  ∀ f : Cn n → ℂ, DifferentiableOn ℂ f D →
    Typical Q g s (fun x => f x = 0 → ∀ j, coordinateDeriv j f x = 0)

def jetList (f : Cn n → ℂ) (l : List (Fin n)) :=
  l.foldl (fun h j => coordinateDeriv j h) f

lemma jetStep (f : Cn n → ℂ) (l : List (Fin n)) (j : Fin n) :
    jetList f (l ++ [j]) = coordinateDeriv j (jetList f l) := by
  simp [jetList]

lemma jetDiff (o : IsOpen D) (f : Cn n → ℂ) (hf : DifferentiableOn ℂ f D)
    (l : List (Fin n)) : DifferentiableOn ℂ (jetList f l) D := by
  induction l using List.reverseRecOn with
  | nil => exact hf
  | append_singleton l j ih => rw [jetStep]; exact partialDiff o _ ih _

lemma mixedList (f : Cn n → ℂ) (α : MultiIndex n) :
    ∃ l, mixedDeriv α f = jetList f l := by
  unfold mixedDeriv
  generalize List.finRange n = t
  induction t using List.reverseRecOn with
  | nil => exact ⟨[],rfl⟩
  | append_singleton t j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    generalize α j = r
    induction r with
    | zero => exact ih
    | succ r hr =>
      obtain ⟨l,hl⟩ := hr
      exact ⟨l ++ [j],by rw [jetStep,Function.iterate_succ_apply',hl]⟩

/-- Exclude simple zeros for all finite strings of partial derivatives.
At any remaining zero, every Taylor coefficient vanishes. -/
lemma stable (o : IsOpen D) (sub : s ⊆ D) (H : NoSimple Q g s D) (f : Cn n → ℂ)
    (hf : DifferentiableOn ℂ f D) :
    Typical Q g s (fun x => ∀ᶠ y in 𝓝 x, f y = 0 ↔ f x = 0) := by
  apply (allTyp (fun l => H _ (jetDiff o f hf l))).mono
  intro x hx h
  by_cases he : f x = 0
  · have zero (l : List (Fin n)) : jetList f l x = 0 := by
      induction l using List.reverseRecOn with
      | nil => exact he
      | append_singleton l j ih => rw [jetStep]; exact h l ih j
    obtain ⟨r,_,c,hc⟩ := (holomorphicIff o).mpr hf x (sub hx)
    have cz (α : MultiIndex n) : c α = 0 := by
      obtain ⟨l,hl⟩ := mixedList f α
      have hn : multiFactorial α ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
      apply (mul_eq_zero.mp _).resolve_left (show (multiFactorial α : ℂ) ≠ 0 by exact_mod_cast hn)
      rw [← (powerMixed hc α).2.2.2.2,hl,zero]
    have hn : polydisc x r ∈ 𝓝 x := by
      unfold polydisc
      simp only [ofPred_forall]
      exact Filter.iInter_mem.mpr fun j =>
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using r.property j)
    filter_upwards [hn] with y hy
    exact iff_of_true ((hc.2 y hy).unique (by simp [cz])) he
  · filter_upwards [(hf.continuousOn.continuousAt (o.mem_nhds (sub hx))).eventually_ne he]
      with y hy using iff_of_false hy he

lemma matrixStable (o : IsOpen D) (sub : s ⊆ D) (H : NoSimple Q g s D)
    (A : Cn n → Mat m k) (h : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) D) :
    Typical Q g s (fun x => ∀ᶠ y in 𝓝 x, Same (A y) (A x)) := by
  have aux (r : ℕ) (a : Fin r → Fin m) (b : Fin r → Fin k) :=
    stable o sub H _ (detDiff (fun z => (A z).submatrix a b) (fun i j => h (a i) (b j)))
  apply (allTyp (fun r => allTyp (fun a => allTyp (aux r a)))).mono
  intro x _ hh
  have he : ∀ᶠ y in 𝓝 x, ∀ r : Fin (m+1), ∀ (a : Fin r → Fin m) (b : Fin r → Fin k),
      ((A y).submatrix a b).det = 0 ↔ ((A x).submatrix a b).det = 0 :=
    eventually_all.mpr fun r => eventually_all.mpr fun a => eventually_all.mpr (hh r a)
  exact he.mono fun y hy r hr => hy ⟨r,Nat.lt_succ_of_le hr⟩
end Stability

/-- Apply constant rank to a scalar function at a simple zero. The slice
through this zero has a linear coordinate projection as its left inverse. -/
lemma slice (cr : Expected.holomorphicConstantRank) {D : Set (Cn n)} (o : IsOpen D)
    (f : Cn n → ℂ) (df : DifferentiableOn ℂ f D) (x : Cn n) (hx : x ∈ D)
    (j : Fin n) (hj : coordinateDeriv j f x ≠ 0) (hz : f x = 0) :
    ∃ (V : Set (Cn n)) (E : Set (Cn (n-1))) (u : Cn (n-1) → Cn n)
      (q : Cn n →L[ℂ] Cn (n-1)), V ∈ 𝓝 x ∧ IsOpen E ∧ DifferentiableOn ℂ u E ∧
      MapsTo u E D ∧ LeftInvOn q u E ∧ ∀ y ∈ V, f y = 0 → q y ∈ E ∧ u (q y) = y := by
  let F : Cn n → Cn 1 := fun z _ => f z
  have dF : DifferentiableOn ℂ F D := differentiableOn_pi.mpr fun _ => df
  have bound (y : Cn n) (_ : y ∈ D) : finrank ℂ (fderiv ℂ F y).range ≤ 1 :=
    (Submodule.finrank_le _).trans ((finrank_pi ℂ).trans (Fintype.card_fin _)).le
  have rk : finrank ℂ (fderiv ℂ F x).range = 1 := by
    apply le_antisymm (bound x hx)
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    have h0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    apply hj
    change coordinateDeriv j ((ContinuousLinearMap.proj 0 : Cn 1 →L[ℂ] ℂ) ∘ F) x = 0
    rw [Power.coord ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt.comp x
      (dF.differentiableAt (o.mem_nhds hx)).hasFDerivAt)]
    change (fderiv ℂ F x).toLinearMap (Pi.single j 1) 0 = 0
    rw [h0]; rfl
  obtain ⟨p,q,V,ε,G,h,he,ov,xv,vd,_,dg,mf,mg,l,r,_⟩ :=
    cr ((holomorphicMapIff o).mpr dF) hx rk bound
  let b := p (F x)
  let E := Metric.ball (q x) ε
  have hb : b ∈ Metric.ball (p (F x)) ε := Metric.mem_ball_self he
  refine ⟨V,E,fun z => G (b,z),q,ov.mem_nhds xv,Metric.isOpen_ball,?_,
    fun z h' => vd (mg (show (b,z) ∈ _ from ⟨hb,h'⟩)),?_,?_⟩
  · exact dg.comp (differentiableOn_const b |>.prodMk differentiableOn_id)
      (fun z h' => ⟨hb,h'⟩)
  · intro z h'
    exact congrArg Prod.snd (r (show (b,z) ∈ _ from ⟨hb,h'⟩))
  · intro y hy hy'
    have e : b = p (F y) := congrArg p (funext fun _ => hz.trans hy'.symm)
    refine ⟨(mf hy).2,?_⟩
    rw [e]; exact l hy

lemma closedImage {D : Set (Cn n)} {g : Cn n → Cn m} {W : Set (Cn m)} {p : Cn m → Cn n}
    (o : IsOpen D) (dg : ContinuousOn g D) (ow : IsOpen W) (dp : ContinuousOn p W)
    (mw : MapsTo g D W) (l : LeftInvOn p g D) : IsLocallyClosed (g '' D) := by
  let U := W ∩ p ⁻¹' D
  have ou : IsOpen U := dp.isOpen_inter_preimage ow o
  have hc : ContinuousOn (g ∘ p) U := dg.comp (dp.mono inter_subset_left) fun _ h => h.2
  have hh := (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc)
    (continuous_subtype_val (p := fun y => y ∈ U))).isLocallyClosed.image
      IsInducing.subtypeVal (by rw [Subtype.range_coe]; exact ou.isLocallyClosed)
  convert hh using 1
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    have e := l hz
    refine ⟨⟨g z,mw hz,show p (g z) ∈ D by rw [e]; exact hz⟩,?_,rfl⟩
    exact congrArg g e
  · rintro ⟨z,hz,rfl⟩
    exact ⟨p z,z.property.2,hz⟩

def Good (R : RankTests n) (Z P : Set (Cn n)) := P ⊆ Z ∧ RankPiece R P

/- Induct on the dimension of the parameter domain. Simple zeros can be
handled in smaller dimension, retaining the original equations and recomputing
the differential ranks on each slice. Outside the resulting countable covers,
the equations and all minor tests have locally constant vanishing patterns. -/
set_option maxHeartbeats 1200000 in
lemma paramCover (cr : Expected.holomorphicConstantRank)
    (R : RankTests n) {U Z : Set (Cn n)} (oU : IsOpen U) (hR : R.Holo U)
    (e : Fin k → Cn n → ℂ) (de : ∀ i, DifferentiableOn ℂ (e i) U)
    (eq : ∀ z ∈ U, z ∈ Z ↔ ∀ i, e i z = 0)
    (m : ℕ) (D : Set (Cn m)) (g : Cn m → Cn n) (W : Set (Cn n)) (p : Cn n → Cn m)
    (o : IsOpen D) (dg : DifferentiableOn ℂ g D) (mu : MapsTo g D U)
    (ow : IsOpen W) (dp : DifferentiableOn ℂ p W) (mw : MapsTo g D W) (l : LeftInvOn p g D) :
    Typical (Good R Z) g (D ∩ g ⁻¹' Z) (fun _ => False) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let s := D ∩ g ⁻¹' Z
    have H : NoSimple (Good R Z) g s D := by
      intro f df
      apply localTyp
      intro x hx h
      obtain ⟨hz,hj⟩ := not_imp.mp h
      obtain ⟨j,hj⟩ := not_forall.mp hj
      obtain ⟨V,E,u,q,hv,oe,du,md,lu,inv⟩ := slice cr o f df x hx.1 j hj hz
      have lt : m - 1 < m := by have := j.isLt; omega
      obtain ⟨C,hc,hq,hcov⟩ := ih (m-1) lt E (g ∘ u) (q ∘ p) oe
        (dg.comp du md) (mu.comp md) (q.differentiable.comp_differentiableOn dp)
        (mw.comp md) (fun z h' => by simp only [Function.comp_apply,l (md h'),lu h'])
      refine ⟨V,hv,C,hc,hq,?_⟩
      intro y hy hn hy0
      obtain ⟨hqy,ey⟩ := inv y hy.2 hy0
      exfalso
      apply hcov (q y) ⟨hqy,?_⟩
      · simpa only [Function.comp_apply,ey] using hn
      · change g (u (q y)) ∈ Z
        rw [ey]; exact hy.1.2
    have he := allTyp (fun i => stable o (show s ⊆ D from inter_subset_left) H _
      ((de i).comp dg mu))
    have hf (i : Fin R.t) := matrixStable o (show s ⊆ D from inter_subset_left) H _
      (jacDiff o _ (((holomorphicMapIff oU).mp (hR.1 i)).comp dg mu))
    have hm (i : Fin R.s) := matrixStable o (show s ⊆ D from inter_subset_left) H
      (R.mat i ∘ g) (fun j k => (powerDifferentiable (hR.2 i j k)).comp dg mu)
    obtain ⟨C,hc,hq,hcov⟩ := (he.both (allTyp hf)).both (allTyp hm)
    have rest : Typical (Good R Z) g (s \ g ⁻¹' ⋃₀ C) (fun _ => False) := by
      apply localTyp
      intro x hx _
      obtain ⟨⟨h1,h2⟩,h3⟩ := hcov x hx.1 hx.2
      obtain ⟨O,ho,op,xo⟩ := mem_nhds_iff.mp (inter_mem (o.mem_nhds hx.1.1)
        (inter_mem (eventually_all.mpr h1) (inter_mem (eventually_all.mpr h2)
          (eventually_all.mpr h3))))
      have od : O ⊆ D := fun y hy => (ho hy).1
      have good : Good R Z (g '' O) := by
        constructor
        · rintro _ ⟨y,hy,rfl⟩
          exact (eq _ (mu (od hy))).mpr fun i => ((ho hy).2.1 i).mpr
            ((eq _ (mu hx.1.1)).mp hx.1.2 i)
        refine ⟨closedImage op (dg.continuousOn.mono od) ow dp.continuousOn
          (mw.mono_left od) (l.mono od),m,O,g,W,p,(holomorphicMapIff op).mpr (dg.mono od),
          rfl,image_subset_iff.mpr (mw.mono_left od),(holomorphicMapIff ow).mpr dp,l.mono od,?_,?_,?_⟩
        · intro i
          refine ⟨(jac (R.f i ∘ g) x).rank,fun y hy => ?_⟩
          rw [← jacRank]
          exact eqRank ((ho hy).2.2.1 i)
        · exact fun i => ⟨(R.mat i (g x)).rank,fun y hy => eqRank ((ho hy).2.2.2 i)⟩
        · rintro i r hr a b _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
          exact ((ho hy).2.2.2 i r hr a b).trans ((ho hz).2.2.2 i r hr a b).symm
      exact ⟨O,op.mem_nhds xo,{g '' O},countable_singleton _,by simpa using good,
        fun y hy hn => hn ⟨_,rfl,y,hy.2,rfl⟩⟩
    obtain ⟨B,cb,qb,kb⟩ := rest
    refine ⟨C ∪ B,hc.union cb,fun P hp => hp.elim (hq P) (qb P),?_⟩
    intro y hy hn
    rw [sUnion_union,mem_union,not_or] at hn
    exact kb y ⟨hy,hn.1⟩ hn.2

lemma cover (cr : Expected.holomorphicConstantRank) : Expected.rankPieces := by
  intro n U Z R ha hr
  suffices h : Typical (Good R Z) id Z (fun _ => False) by
    obtain ⟨C,hc,he,hg⟩ := finishCover h (fun _ hh => hh.1)
    exact ⟨C,hc,he,fun _ h => (hg _ h).2⟩
  apply localTyp
  intro x hx _
  obtain ⟨V,ov,xv,vu,k,e,de,eq⟩ := ha.2.2 x (ha.2.1 hx)
  have hr' : R.Holo V := ⟨fun i => (holomorphicMapIff ov).mpr
    (((holomorphicMapIff ha.1).mp (hr.1 i)).mono vu),fun i j l =>
      (holomorphicIff ov).mpr ((powerDifferentiable (hr.2 i j l)).mono vu)⟩
  refine ⟨V,ov.mem_nhds xv,?_⟩
  rw [inter_comm]
  exact paramCover cr R ov hr' e (fun i => powerDifferentiable (de i)) eq n V id V id
    ov differentiableOn_id (fun _ h => h) ov differentiableOn_id (fun _ h => h) (fun _ _ => rfl)

lemma atlas (cr : Expected.holomorphicConstantRank) : Expected.atlasRankPieces.{u} := by
  intro X _ _ A hA
  let Q := fun P : Set X => IsLocallyClosed P ∧ ∃ M ∈ A, P ⊆ M.D ∧
    RankPiece M.tests (M.e '' (Subtype.val ⁻¹' P))
  apply finishCover (Q := Q) _ (fun _ _ => subset_univ _)
  apply localTyp
  intro x _ _
  obtain ⟨M,hm,hx⟩ := hA x
  obtain ⟨C,hc,he,hg⟩ := cover cr M.tests M.analytic M.holo
  let L := fun P => Subtype.val '' (M.e ⁻¹' P)
  refine ⟨M.D,M.op.mem_nhds hx,L '' C,hc.image _,?_,?_⟩
  · rintro _ ⟨P,hp,rfl⟩
    have lc := (hg P hp).1.preimage M.emb.continuous
    refine ⟨lc.image IsInducing.subtypeVal (by rw [Subtype.range_coe]; exact M.op.isLocallyClosed),
      M,hm,?_,?_⟩
    · rintro _ ⟨z,_,rfl⟩; exact z.property
    · have sub : P ⊆ range M.e := he ▸ subset_sUnion_of_mem hp
      unfold L
      rw [preimage_image_eq _ Subtype.val_injective,image_preimage_eq_inter_range,
        inter_eq_self_of_subset_left sub]
      exact hg P hp
  · intro y hy hn
    let z : M.D := ⟨y,hy.2⟩
    have h : M.e z ∈ ⋃₀ C := he.symm ▸ mem_range_self z
    obtain ⟨P,hp,hz⟩ := h
    exact hn ⟨_,⟨P,hp,rfl⟩,z,hz,rfl⟩

section Branch
variable {a x : Cn n} {F S G : AnalyticSetGerm a} {Y Z T : Set (Cn n)} {d : ℕ}

lemma restrictHolo {V U : Set (Cn n)} {f : Cn n → Cn m} (h : HolomorphicMapOn f U)
    (o : IsOpen V) (s : V ⊆ U) : HolomorphicMapOn f V :=
  (holomorphicMapIff o).mpr (((holomorphicMapIff h.1).mp h).mono s)

lemma regTransfer (h : ReducedRegularAt Z x d) (eq : ∀ᶠ y in 𝓝 x, y ∈ Z ↔ y ∈ T) :
    ReducedRegularAt T x d := by
  obtain ⟨O,ho,op,xo⟩ := mem_nhds_iff.mp eq
  obtain ⟨hx,U,V,f,g,xu,hf,hg,mf,mg,l,r⟩ := h
  have ov := ((holomorphicMapIff hg.1).mp hg).continuousOn.isOpen_inter_preimage hg.1 op
  have sub : (U ∩ O) ∩ T ⊆ U ∩ Z := fun y hy => ⟨hy.1.1,(ho hy.1.2).mpr hy.2⟩
  refine ⟨(ho xo).mp hx,U ∩ O,V ∩ g ⁻¹' O,f,g,⟨xu,xo⟩,
    restrictHolo hf (hf.1.inter op) inter_subset_left,restrictHolo hg ov inter_subset_left,
    ?_,?_,l.mono sub,r.mono inter_subset_left⟩
  · intro y hy
    refine ⟨mf (sub hy),show g (f y) ∈ O from ?_⟩
    rw [l (sub hy)]
    exact hy.1.2
  · intro y hy
    exact ⟨⟨(mg hy.1).1,hy.2⟩,(ho hy.2).mp (mg hy.1).2⟩

lemma regNear (h : ReducedRegularAt Z x d) :
    ∀ᶠ y in 𝓝 x, y ∈ Z → ReducedRegularAt Z y d := by
  obtain ⟨_,U,V,f,g,hx,hf,t⟩ := h
  filter_upwards [hf.1.mem_nhds hx] with y hy hz using ⟨hz,U,V,f,g,hy,hf,t⟩

lemma repEqns (r : RepresentsGerm S Z) :
    ∃ U : Set (Cn n), IsOpen U ∧ a ∈ U ∧ ∃ k : ℕ, ∃ e : Fin k → Cn n → ℂ,
      (∀ i, HolomorphicOn (e i) U) ∧ ∀ y ∈ U, y ∈ Z ↔ ∀ i, e i y = 0 := by
  obtain ⟨W,A,aw,ha,h⟩ := S.property
  obtain ⟨V,ov,av,_,k,e,de,eq⟩ := ha.2.2 a aw
  obtain ⟨O,ho,op,ao⟩ := mem_nhds_iff.mp (Germ.coe_eq.mp (r.trans h.symm))
  refine ⟨V ∩ O,ov.inter op,⟨av,ao⟩,k,e,fun i => (holomorphicIff (ov.inter op)).mpr
    ((powerDifferentiable (de i)).mono inter_subset_left),?_⟩
  intro y hy
  exact (iff_of_eq (ho hy.2)).trans (eq y hy.1)

lemma repClosed (r : RepresentsGerm S Z) :
    ∃ U : Set (Cn n), IsOpen U ∧ a ∈ U ∧ IsLocallyClosed (U ∩ Z) ∧
      ∀ x ∈ U, x ∉ Z → Zᶜ ∈ 𝓝 x := by
  obtain ⟨U,ou,au,k,e,de,eq⟩ := repEqns r
  have cl : IsClosed ((Subtype.val : U → Cn n) ⁻¹' Z) := by
    have he : ((Subtype.val : U → Cn n) ⁻¹' Z) = ⋂ i, {y : U | e i y = 0} := by
      ext y
      simpa only [mem_preimage,mem_iInter,mem_ofPred_eq] using eq y y.property
    rw [he]
    exact isClosed_iInter fun i => isClosed_eq
      (continuousOn_iff_continuous_domRestrict.mp (powerDifferentiable (de i)).continuousOn)
      continuous_const
  have lc := cl.isLocallyClosed.image IsInducing.subtypeVal
    (by rw [Subtype.range_coe]; exact ou.isLocallyClosed)
  rw [image_preimage_eq_inter_range,Subtype.range_coe,inter_comm] at lc
  refine ⟨U,ou,au,lc,?_⟩
  intro y hy hn
  have op := ou.isOpenMap_subtype_val _ cl.isOpen_compl
  exact mem_of_superset (op.mem_nhds (show y ∈ _ from ⟨⟨y,hy⟩,hn,rfl⟩))
    (image_subset_iff.mpr fun _ ht => ht)

lemma interRep (r : RepresentsGerm S Z) (t : RepresentsGerm G T) :
    ∃ I : AnalyticSetGerm a, RepresentsGerm I (Z ∩ T) := by
  obtain ⟨U,ou,au,k,e,de,eq⟩ := repEqns r
  obtain ⟨V,ov,av,l,f,df,ef⟩ := repEqns t
  let W := U ∩ V
  have ow := ou.inter ov
  have aw : a ∈ W := ⟨au,av⟩
  refine ⟨⟨((fun y => y ∈ Z ∩ T) : Germ (𝓝 a) Prop),W,W ∩ (Z ∩ T),aw,
    ⟨ow,inter_subset_left,?_⟩,Germ.coe_eq.mpr ?_⟩,rfl⟩
  · intro x hx
    refine ⟨W,ow,hx,Subset.rfl,k+l,Fin.append e f,?_,?_⟩
    · rw [Fin.forall_fin_add]
      simp only [Fin.append_left,Fin.append_right]
      exact ⟨fun i => (holomorphicIff ow).mpr ((powerDifferentiable (de i)).mono inter_subset_left),
        fun i => (holomorphicIff ow).mpr ((powerDifferentiable (df i)).mono inter_subset_right)⟩
    · intro y hy
      rw [Fin.forall_fin_add]
      simp only [Fin.append_left,Fin.append_right,mem_inter_iff,eq y hy.1,ef y hy.2,
        hy,true_and]
  · filter_upwards [ow.mem_nhds aw] with y hy
    exact propext (and_iff_right hy)

lemma repLe (r : RepresentsGerm S Z) (t : RepresentsGerm G T) :
    S ≤ G ↔ ∀ᶠ y in 𝓝 a, y ∈ Z → y ∈ T := by
  change S.val ≤ G.val ↔ _
  rw [← show _ = S.val from r,← show _ = G.val from t]
  exact Germ.coe_le

/-- A neighborhood in which all remaining smooth points lie on the next
branch would produce regular points of dimension d on a proper intersection
arbitrarily near the center. -/
lemma avoid (drop : Expected.dimensionDrop) (r : RepresentsGerm S Z)
    (hs : GermBranch F S) (hd : GermDimension S d) (B : Set (Set (Cn n))) (hb : B.Finite)
    (other : ∀ T ∈ B, ∃ G, RepresentsGerm G T ∧ GermBranch F G ∧ G ≠ S) :
    ∃ᶠ x in 𝓝 a, ReducedRegularAt Z x d ∧ (⋃₀ B)ᶜ ∈ 𝓝 x := by
  induction B, hb using Set.Finite.induction_on with
  | empty =>
    obtain ⟨A,hA,hfreq⟩ := hd.1
    have he : ∀ᶠ y in 𝓝 a, y ∈ A ↔ y ∈ Z :=
      (Germ.coe_eq.mp (hA.trans r.symm)).mono fun _ h => iff_of_eq h
    exact (hfreq.and_eventually (eventually_eventually_nhds.mpr he)).mono
      fun x hx => ⟨regTransfer hx.1 hx.2,by simp⟩
  | @insert T B _ _ ih =>
    obtain ⟨G,t,hg,ne⟩ := other T (mem_insert _ _)
    obtain ⟨I,ri⟩ := interRep r t
    have lt : I < S := by
      have le : I ≤ S := (repLe ri r).mpr (.of_forall fun _ h => h.1)
      have le' : I ≤ G := (repLe ri t).mpr (.of_forall fun _ h => h.2)
      exact lt_of_le_not_ge le fun h => ne (hs.2.2 G hg.1 (h.trans le') hg.2.1)
    have small : ∀ᶠ x in 𝓝 a, ¬ ReducedRegularAt (Z ∩ T) x d := by
      apply not_frequently.mp
      intro h
      exact (Nat.lt_irrefl d) (drop S I hs.1 lt d hd d ⟨_,ri,h⟩)
    obtain ⟨U,ou,au,_,closed⟩ := repClosed t
    have freq := ih (fun A h => other A (mem_insert_of_mem _ h))
    intro bad
    obtain ⟨x,⟨reg,away⟩,nreg,xu,badx⟩ := (freq.and_eventually
      (small.and ((eventually_mem_set.mpr (ou.mem_nhds au)).and
        (eventually_eventually_nhds.mpr bad)))).exists
    apply nreg
    apply regTransfer reg
    filter_upwards [regNear reg,eventually_eventually_nhds.mpr away,ou.mem_nhds xu,badx]
      with y ry ay yu by'
    refine ⟨fun hy => ⟨hy,?_⟩,fun h => h.1⟩
    by_contra hn
    apply by' ⟨ry hy,?_⟩
    rw [sUnion_insert,compl_union]
    exact inter_mem (closed y yu hn) ay

lemma branch (drop : Expected.dimensionDrop) : Expected.branchRankPatch := by
  intro n d a F S Y Z fy sz hs hd _ B hb other C hc cov hl N hn
  obtain ⟨U,ou,au,lc,_⟩ := repClosed sz
  have sub := (repLe sz fy).mp hs.2.1
  have nn : N ∩ U ∈ 𝓝 a := inter_mem hn (ou.mem_nhds au)
  obtain ⟨x,⟨reg,away⟩,nx⟩ := ((avoid drop sz hs hd B hb other).and_eventually
    (eventually_eventually_nhds.mpr (inter_mem nn sub))).exists
  obtain ⟨V,hv,ov,xv⟩ := mem_nhds_iff.mp
    (inter_mem away (inter_mem (regNear reg) nx))
  have vu : V ⊆ U := fun _ h => (hv h).2.2.1.2
  have cl : IsLocallyClosed (V ∩ Z) := by
    have h := ov.isLocallyClosed.inter lc
    rwa [← inter_assoc, inter_eq_self_of_subset_left vu] at h
  have vy : V ∩ Z ⊆ Y := fun _ h => (hv h.1).2.2.2 h.2
  obtain ⟨P,hp,W,ow,⟨y,yw,yv,yz⟩,pw⟩ :=
    patch _ cl ⟨x,xv,reg.1⟩ C hc (vy.trans cov) hl
  refine ⟨P,hp,W ∩ V,ow.inter ov,fun _ h => (hv h.2).2.2.1.1,
    ⟨y,⟨yw,yv⟩,yz⟩,?_,?_,?_⟩
  · exact fun _ h => ⟨pw ⟨h.1.1,h.1.2,h.2⟩,vy ⟨h.1.2,h.2⟩⟩
  · exact disjoint_left.mpr fun _ h => (hv h.2).1
  · exact fun _ h => (hv h.1.2).2.1 h.2
end Branch
end RP

theorem rankPieces_conditional : Expected.holomorphicConstantRank → Expected.rankPieces :=
  RP.cover

theorem atlasRankPieces_conditional : Expected.holomorphicConstantRank → Expected.atlasRankPieces.{u} :=
  RP.atlas

theorem branchRankPatch_conditional : Expected.dimensionDrop → Expected.branchRankPatch :=
  RP.branch

theorem openRankPatch_conditional : Expected.openRankPatch := RP.patch

end FourVolumes.AN05

universe v8_closure_75e426c38a9ce727_u0
theorem _root_.«FourVolumes».«AN05».«atlasRankPieces» : _root_.«FourVolumes».«AN05».«Expected».«atlasRankPieces».{v8_closure_75e426c38a9ce727_u0} :=
  @_root_.«FourVolumes».«AN05».«atlasRankPieces_conditional».{v8_closure_75e426c38a9ce727_u0} (@_root_.«FourVolumes».«AN05».«holomorphicConstantRank»)
theorem _root_.«FourVolumes».«AN05».«branchRankPatch» : _root_.«FourVolumes».«AN05».«Expected».«branchRankPatch» :=
  @_root_.«FourVolumes».«AN05».«branchRankPatch_conditional» (@_root_.«FourVolumes».«AN05».«dimensionDrop»)
theorem _root_.«FourVolumes».«AN05».«openRankPatch» : _root_.«FourVolumes».«AN05».«Expected».«openRankPatch» :=
  @_root_.«FourVolumes».«AN05».«openRankPatch_conditional»
theorem _root_.«FourVolumes».«AN05».«rankPieces» : _root_.«FourVolumes».«AN05».«Expected».«rankPieces» :=
  @_root_.«FourVolumes».«AN05».«rankPieces_conditional» (@_root_.«FourVolumes».«AN05».«holomorphicConstantRank»)
