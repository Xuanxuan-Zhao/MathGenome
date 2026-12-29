import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.AdjointCap
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.UniformRadius
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MetricAdjoint
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C01_05
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace FourVolumes.EQ01.AdjointCap
open Spatial.Spec Symbols.Spec MetricAdjoint.Spec C01_05.Spec Series.Spec UniformRadius.Spec Spec
open Filter Topology Matrix
open scoped Classical ContDiff
open P102.U4 (partialWord coordinateVector partialWord_append)
open private axisSymbol lower unitScale from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C01_05
open private wsum wadd from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MetricAdjoint
set_option maxHeartbeats 1000000
variable {d N m : ℕ}

abbrev X (d : ℕ) := Space (d+1)
abbrev J (d N m : ℕ) := MixedJet d (fun _ : Fin N => m)
def emb (i : Fin (d+1)) : X d →L[ℝ] Point d :=
  ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (EuclideanSpace.proj ((finSuccEquiv' i).symm j))

@[simp] lemma emb_apply (i : Fin (d+1)) (x : X d) (j) :
    emb i x j = (x ((finSuccEquiv' i).symm j) : ℂ) := rfl

lemma word (i : Fin (d+1)) {x : X d} {f : Point d → ℂ}
    (hf : AnalyticAt ℂ f (emb i x)) (l : List (Fin (d+1))) :
    partialWord (f ∘ emb i) l x = (l.map (finSuccEquiv' i)).foldr partialAt f (emb i x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih =>
    let g := (l.map (finSuccEquiv' i)).foldr partialAt f
    have hg : AnalyticAt ℂ g (emb i x) := GermTransfer.analyticFold hf _
    have e : partialWord (f ∘ emb i) l =ᶠ[𝓝 x] g ∘ emb i := by
      filter_upwards [(emb i).continuous.continuousAt.eventually hf.eventually_analyticAt] with y hy
      exact ih hy
    have a : emb i (coordinateVector _ j) = Pi.single (finSuccEquiv' i j) 1 := by
      ext k : 1
      simp [coordinateVector,Pi.single_apply,eq_comm]
      by_cases hh : k = finSuccEquiv' i j
      · subst k; simp
      · have hn : j ≠ (finSuccEquiv' i).symm k := fun h => hh ((finSuccEquiv' i).eq_symm_apply.mp h).symm
        simp [hn,hh]
    simp only [partialWord]
    rw [e.fderiv_eq, ((hg.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
      (emb i).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,a]
    simp only [List.map_cons,List.foldr_cons,partialAt]
    change fderiv ℂ g _ _ = fderiv ℂ g _ _
    congr 1
    ext k : 1
    simp [Pi.single_apply]

lemma timeWord (i : Fin (d+1)) {x : X d} {f : Point d → ℂ}
    (hf : AnalyticAt ℂ f (emb i x)) (k : ℕ) :
    multiPartial (f ∘ emb i) (Multiset.replicate k i) x =
      (partialAt none)^[k] f (emb i x) := by
  have e : (Multiset.replicate k i).sort (· ≤ ·) = List.replicate k i := by
    apply List.eq_replicate_iff.mpr
    simp [Multiset.mem_replicate]
  change partialWord _ _ _ = _
  rw [e, word i hf,List.map_replicate,finSuccEquiv'_at]
  suffices (List.replicate k (none : Option (Fin d))).foldr partialAt f = (partialAt none)^[k] f by rw [this]
  clear e
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.foldr_cons,ih,Function.iterate_succ_apply']

lemma encode (i : Fin (d+1)) (k : Fin N) (l : List (Fin (d+1)))
    (hl : l.length ≤ m) (ht : (l : Multiset _).count i < m) :
    ∃ j : J d N m, j.1 = k ∧ (l.map (finSuccEquiv' i)).Perm (jetIndex j).toMultiset.toList := by
  let s : Multiset (Option (Fin d)) := ↑(l.map (finSuccEquiv' i))
  have hs : s.card ≤ m := by simpa [s]
  have h : s.count none < m := by
    simpa only [s,Multiset.map_coe,finSuccEquiv'_at] using
      (Multiset.count_map_eq_count' (finSuccEquiv' i) (↑l) (finSuccEquiv' i).injective i).trans_lt ht
  let p := fun z : Fin d => (⟨s.count (some z), Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans hs)⟩ : Fin (m+1))
  have hp : (∑ z, (p z).val) + s.count none ≤ m := by
    have he : ∑ z, s.count z = s.card := Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)
    rw [Fintype.sum_option, add_comm] at he
    exact he.le.trans hs
  let j : J d N m := ⟨k,⟨(⟨_,h⟩,p),hp⟩⟩
  refine ⟨j,rfl,?_⟩
  have e : s = (jetIndex j).toMultiset := by
    ext z
    rw [Finsupp.count_toMultiset]
    cases z <;> rfl
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.coe_toList]
  exact e

lemma anaWord {x : X d} {f : X d → ℂ} (hf : AnalyticAt ℝ f x) (l : List (Fin (d+1))) :
    AnalyticAt ℝ (partialWord f l) x := by
  induction l with
  | nil => exact hf
  | cons j l ih => exact ((ContinuousLinearMap.apply ℝ ℂ (coordinateVector _ j)).analyticAt _).comp ih.fderiv

lemma sumWord {I : Type} [Fintype I] {x : X d} {f : I → X d → ℂ}
    (hf : ∀ j, AnalyticAt ℝ (f j) x) (l : List (Fin (d+1))) :
    partialWord (fun y => ∑ j, f j y) l x = ∑ j, partialWord (f j) l x := by
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp
    (eventually_all.mpr (fun j => (hf j).eventually_analyticAt))
  exact wsum (Ω := ⟨s,ho⟩) (fun j y hy => (hs hy j).contDiffAt.contDiffWithinAt) l x hx

lemma productStep {x : X d} {c f : X d → ℂ} (hc : AnalyticAt ℝ c x) (hf : AnalyticAt ℝ f x)
    (l b : List (Fin (d+1))) (j : Fin (d+1)) :
    partialWord (fun y => c y * partialWord f b y) (l ++ [j]) x =
    partialWord (fun y => c y * partialWord f (j :: b) y) l x +
    partialWord (fun y => partialWord c [j] y * partialWord f b y) l x := by
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp (hc.eventually_analyticAt.and hf.eventually_analyticAt)
  rw [partialWord_append]
  apply wadd (Ω := ⟨s,ho⟩)
    (fun y hy => ((hs hy).1.mul (anaWord (hs hy).2 (j :: b))).contDiffAt.contDiffWithinAt)
    (fun y hy => ((anaWord (hs hy).1 [j]).mul (anaWord (hs hy).2 b)).contDiffAt.contDiffWithinAt) _ l x hx
  intro y hy
  simp only [partialWord, fderiv_fun_mul (hs hy).1.differentiableAt
    (anaWord (hs hy).2 b).differentiableAt, _root_.add_apply, _root_.smul_apply, smul_eq_mul,Pi.mul_apply]
  ring

abbrev Sol (d N : ℕ) := Point d → Fin N → ℂ
def valJ (v : Sol d N) (z : Point d) (j : J d N m) :=
  mixedPartial (jetIndex j) (fun y => v y j.1) z
def high (m : ℕ) (v : Sol d N) (z : Point d) (k : Fin N) :=
  (partialAt none)^[m] (fun y => v y k) z
lemma component {v : Sol d N} {z} (hv : AnalyticAt ℂ v z) (k : Fin N) :
    AnalyticAt ℂ (fun y => v y k) z :=
  ((ContinuousLinearMap.proj k : (Fin N → ℂ) →L[ℂ] ℂ).analyticAt _).comp hv

/-- Keep the pure time term separate while distributing derivatives over the product. -/
lemma expand (i : Fin (d+1)) (k : Fin N) (l b : List (Fin (d+1))) (hl : (l ++ b).length ≤ m)
    (c : X d → ℂ) (hc : AnalyticAt ℝ c 0) :
    ∃ B : J d N m → X d → ℂ, (∀ j, AnalyticAt ℝ (B j) 0) ∧
      ∀ᶠ x in 𝓝 (0 : X d), ∀ v : Sol d N, AnalyticAt ℂ v (emb i x) →
        partialWord (fun y => c y * partialWord (fun t => v (emb i t) k) b y) l x =
        (if (↑(l ++ b) : Multiset _).count i < m then 0 else c x * high m v (emb i x) k) +
        ∑ j, B j x * valJ v (emb i x) j := by
  induction l using List.reverseRecOn generalizing b c with
  | nil =>
    simp only [List.nil_append,partialWord] at hl ⊢
    by_cases h : (b : Multiset _).count i < m
    · obtain ⟨j,hk,hp⟩ := encode i k b hl h
      refine ⟨fun r => if r = j then c else fun _ => 0,fun r => by dsimp only; split <;> first | exact hc | exact analyticAt_const, ?_⟩
      filter_upwards with x v hv
      have e := (GermTransfer.foldPerm (component hv k) hp).eq_of_nhds
      rw [ite_eq_left h,zero_add,Finset.sum_eq_single j,ite_eq_left rfl]
      · have hw := word i (component hv k) b
        rw [e] at hw
        refine (congrArg (c x * ·) hw).trans ?_
        simp only [valJ,hk,mixedPartial]
      · intro r _ hr; simp [hr]
      · simp
    · have he : (b : Multiset _) = Multiset.replicate m i :=
        le_antisymm (by
          have t := Multiset.le_count_iff_replicate_le.mp (le_of_not_gt h)
          exact (Multiset.eq_of_le_of_card_le t (by simpa using hl)).ge)
          (Multiset.le_count_iff_replicate_le.mp (le_of_not_gt h))
      refine ⟨fun _ _ => 0,fun _ => analyticAt_const,?_⟩
      filter_upwards with x v hv
      have hb : (Multiset.replicate m i).sort (· ≤ ·) = b := by
        have eqb : b = List.replicate m i := by
          apply List.eq_replicate_iff.mpr
          constructor
          · simpa using congrArg Multiset.card he
          · intro a ha; exact (Multiset.mem_replicate.mp (he ▸ (show a ∈ (↑b : Multiset _) from ha))).2
        rw [eqb]; apply List.eq_replicate_iff.mpr; simp [Multiset.mem_replicate]
      have et := timeWord i (component hv k) m
      change partialWord _ _ _ = _ at et
      rw [hb] at et
      simp only [ite_eq_right h,zero_mul,Finset.sum_const_zero,add_zero]
      exact congrArg (c x * ·) et
  | append_singleton l j ih =>
    simp only [List.append_assoc,List.singleton_append] at hl ⊢
    have hb : (l ++ b).length < m := by simp at hl ⊢; omega
    obtain ⟨B,hB,eB⟩ := ih (j :: b) hl c hc
    obtain ⟨C,hC,eC⟩ := ih b hb.le _ (anaWord hc [j])
    refine ⟨fun r x => B r x + C r x,fun r => (hB r).add (hC r),?_⟩
    filter_upwards [eB,eC,hc.eventually_analyticAt] with x h1 h2 hx v hv
    have hf : AnalyticAt ℝ (fun t => v (emb i t) k) x :=
      ((component hv k).restrictScalars (𝕜 := ℝ)).comp ((emb i).analyticAt _)
    rw [productStep hx hf,h1 v hv,h2 v hv,ite_eq_left ((Multiset.count_le_card i (↑(l ++ b))).trans_lt hb)]
    simp only [add_mul,Finset.sum_add_distrib,zero_add,add_assoc]

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
lemma detAna (M : X d → Mat N) (h : ∀ j k, AnalyticAt ℝ (fun x => M x j k) 0) :
    AnalyticAt ℝ (fun x => (M x).det) 0 := by
  simp only [det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => h _ _)

lemma invAna (M : X d → Mat N) (h : ∀ j k, AnalyticAt ℝ (fun x => M x j k) 0)
    (hu : IsUnit (M 0)) (j k : Fin N) : AnalyticAt ℝ (fun x => (M x)⁻¹ j k) 0 := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,adjugate_apply]
  apply ((detAna M h).inv ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero).mul
  apply detAna
  intro a b
  simp only [updateRow_apply]
  by_cases ha : a = k
  · simp only [ite_eq_left ha]; exact analyticAt_const
  · simp only [ite_eq_right ha]; exact h _ _

lemma extend (i : Fin (d+1)) (c : X d → ℂ) (hc : AnalyticAt ℝ c 0) :
    ∃ F : Point d → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ x in 𝓝 (0 : X d), F (emb i x) = c x := by
  let L : X d →L[ℝ] (Option (Fin d) → ℝ) :=
    ContinuousLinearMap.pi fun j => EuclideanSpace.proj ((finSuccEquiv' i).symm j)
  let R : (Option (Fin d) → ℝ) →L[ℝ] X d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (finSuccEquiv' i j))
  have e (x : X d) : R (L x) = x := by
    ext j
    change x ((finSuccEquiv' i).symm (finSuccEquiv' i j)) = x j
    rw [Equiv.symm_apply_apply]
  have h : AnalyticAt ℝ (c ∘ R) 0 := (show AnalyticAt ℝ c (R 0) by simpa).comp (R.analyticAt _)
  obtain ⟨f,hf,ef,_⟩ := GermTransfer.complexify 0 _ ((Complex.reCLM.analyticAt _).comp h)
  obtain ⟨g,hg,eg,_⟩ := GermTransfer.complexify 0 _ ((Complex.imCLM.analyticAt _).comp h)
  have hz : (fun j : Option (Fin d) => (((0 : Option (Fin d) → ℝ) j) : ℂ)) = 0 := by ext; simp
  rw [hz] at hf hg
  refine ⟨fun z => f z + g z * Complex.I, hf.add (hg.mul analyticAt_const),?_⟩
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using (L.continuous.tendsto 0)
  filter_upwards [ht.eventually ef,ht.eventually eg] with x a b
  change f (emb i x) = ((c (R (L x))).re : ℂ) at a
  change g (emb i x) = ((c (R (L x))).im : ℂ) at b
  rw [a,b,e,Complex.re_add_im]

abbrev Op (d N m : ℕ) := Coefficients ℂ (d+1) N N m
def lead (i : Fin (d+1)) (A : Op d N m) (x : X d) : Mat N :=
  (-1 : ℂ)^m • (A x (transverse m i))ᴴ

lemma expandAdj (i : Fin (d+1)) (A : Op d N m)
    (ha : ∀ a j k, AnalyticAt ℝ (fun x => A x a j k) 0) (r : Fin N) :
    ∃ B : J d N m → X d → ℂ, (∀ j, AnalyticAt ℝ (B j) 0) ∧
      ∀ᶠ x in 𝓝 (0 : X d), ∀ v : Sol d N, AnalyticAt ℂ v (emb i x) →
        adjoint A (fun _ => 1) (fun _ => 1) (v ∘ emb i) x r =
        (lead i A x).mulVec (high m v (emb i x)) r +
        ∑ j, B j x * valJ v (emb i x) j := by
  let c := fun (a : Index (d+1) m) (k : Fin N) (x : X d) => star (A x a k r)
  have hc (a k) : AnalyticAt ℝ (c a k) 0 :=
    (Complex.conjCLE.analyticAt _).comp (ha a k r)
  let l := fun a : Index (d+1) m => a.2.val.sort (· ≤ ·)
  have hl (a) : (l a ++ []).length ≤ m := by
    simp only [l,List.append_nil,Multiset.length_sort,a.2.property]
    exact Nat.le_of_lt_succ a.1.isLt
  choose B hB eB using fun a k => expand i k (l a) [] (hl a) _ (hc a k)
  let s := fun a : Index (d+1) m => (-1 : ℂ)^a.2.val.card
  refine ⟨fun j x => ∑ a, s a * ∑ k, B a k j x,fun j =>
    Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul
      (Finset.analyticAt_fun_sum _ fun k _ => hB a k j),?_⟩
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (eB a),
    eventually_all.mpr fun a => eventually_all.mpr fun k => (hc a k).eventually_analyticAt]
    with x h1 h2 v hv
  let z := emb i x
  have aux (a) : multiPartial (fun y => (flux A (fun _ => 1) a y).mulVec ((v ∘ emb i) y) r) a.2.val x =
      (if a = transverse m i then ((A x a)ᴴ).mulVec (high m v z) r else 0) +
      ∑ j, (∑ k, B a k j x) * valJ v z j := by
    simp only [flux,Matrix.mul_one,Matrix.mulVec,dotProduct,conjTranspose_apply]
    change partialWord (fun y => ∑ k, c a k y * v (emb i y) k) (l a) x = _
    rw [sumWord (f := fun k y => c a k y * v (emb i y) k)
      (fun k => (h2 a k).mul (((component hv k).restrictScalars (𝕜 := ℝ)).comp ((emb i).analyticAt _)))]
    have h3 (k) := h1 a k v hv
    simp only [List.append_nil,l,Multiset.sort_eq,partialWord] at h3
    simp only [l,h3,Finset.sum_add_distrib]
    congr 1
    · by_cases e : a = transverse m i
      · subst a
        simp [transverse,Sym.replicate,c,z]
      · simp only [ite_eq_right e]; apply Finset.sum_eq_zero; intro k _; exact ite_eq_left (lower i a e)
    · rw [Finset.sum_comm]
      simp only [Finset.sum_mul,z]
  simp only [adjoint,inv_one,Matrix.one_mulVec,divergence,aux,mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (transverse m i)]
    · simp [z,lead,Matrix.smul_mulVec,transverse,Sym.replicate]
    · intro a _ ha; simp [ha]
    · simp
  · conv_rhs => simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc,s,z]

lemma centerSmall {r h : ℝ} (hh : 0 < h) (hr : h < r) :
    dist (atTime (h : ℂ) (0 : Plane d)) 0 < r := by
  rw [dist_zero_right,pi_norm_lt_iff (hh.trans hr)]
  rintro (_|j)
  · simpa [atTime,abs_of_pos hh]
  · simpa [atTime] using hh.trans hr

lemma geometry (i : Fin (d+1)) {r : ℝ} (hr : 0 < r) {U : Set (X d)} (hu : U ∈ 𝓝 0) :
    ∃ h : ℝ, 0 < h ∧ h < r ∧ ∃ V : Set (X d), IsOpen V ∧ cap i h ⊆ V ∧ V ⊆ U ∧
      ∀ x ∈ V, emb i x ∈ Metric.ball (atTime h 0) r := by
  have he : emb i ⁻¹' Metric.ball 0 (r/2) ∈ 𝓝 0 :=
    (emb i).continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hu he)
  obtain ⟨h,hh,ht⟩ := exists_between (show (0 : ℝ) < min (r/2) (min 1 (δ^2/2)) by positivity)
  obtain ⟨hr',ht⟩ := lt_min_iff.mp ht
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ht
  refine ⟨h,hh,by linarith,Metric.ball 0 δ,Metric.isOpen_ball,?_,fun _ hx => (hs hx).1,?_⟩
  · rintro x ⟨ha,hb⟩
    have hp : 0 ≤ x i := le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha
    rw [Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hδ.le,
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succAbove _ i]
    nlinarith
  · intro x hx
    have h0 : dist (emb i x) 0 < r/2 := (hs hx).2
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (dist_triangle_right _ _ 0)
      (by simpa using (add_lt_add h0 (centerSmall (d := d) hh hr')).trans_le (by linarith : r/2+r/2 ≤ r))

lemma polyAna (i : Fin (d+1)) (p : MvPolynomial (Fin (d+1)) ℂ) (z : Point d) :
    AnalyticAt ℂ (fun w : Point d => MvPolynomial.eval (fun j => w (finSuccEquiv' i j)) p) z := by
  induction p using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul ((ContinuousLinearMap.proj _ : Point d →L[ℂ] ℂ).analyticAt _)

/-- Choose the radius and cap before inserting the polynomial source. -/
lemma uniformCap (hm : 0 < m) (i : Fin (d+1))
    (G : Fin N → J d N m → Point d → ℂ) (H : Fin N → Fin N → Point d → ℂ)
    (hg : ∀ a b, AnalyticAt ℂ (G a b) 0) (hh : ∀ a b, AnalyticAt ℂ (H a b) 0)
    {U : Set (X d)} (hu : U ∈ 𝓝 0) :
    ∃ h : ℝ, 0 < h ∧ ∃ V : Set (X d), IsOpen V ∧ cap i h ⊆ V ∧ V ⊆ U ∧
      ∀ q : Fin N → MvPolynomial (Fin (d+1)) ℂ,
      ∃ v : Sol d N, ∀ x ∈ V, AnalyticAt ℂ v (emb i x) ∧
        (∀ a, high m v (emb i x) a =
          (∑ b, H a b (emb i x) * MvPolynomial.eval (fun k => (x k : ℂ)) (q b)) +
          ∑ j, G a j (emb i x) * valJ v (emb i x) j) ∧
        (x i = h → ∀ l < m, ∀ j, multiPartial (fun y => v (emb i y) j) (Multiset.replicate l i) x = 0) := by
  have hG := eventually_all.mpr fun a => eventually_all.mpr fun b => (hg a b).eventually_analyticAt
  have hH := eventually_all.mpr fun a => eventually_all.mpr fun b => (hh a b).eventually_analyticAt
  obtain ⟨R,hR,hRH⟩ := Metric.mem_nhds_iff.mp (hG.and hH)
  obtain ⟨M,_,hM⟩ := UniformRadius.familyBound (0 : Point d) (half_lt_self hR)
    (fun p : Fin N × J d N m => G p.1 p.2) (fun p _ hz => (hRH hz).1 _ _)
  obtain ⟨r,hr,hrR,hs⟩ := UniformRadius.uniform (d := d) (fun _ : Fin N => m) (fun _ => hm)
    (R/4) M (by positivity)
  obtain ⟨h,hp,hl,V,ho,hc,hv,he⟩ := geometry i hr hu
  refine ⟨h,hp,V,ho,hc,hv,?_⟩
  intro q
  let f := fun a (w : Point d) => ∑ b, H a b w * MvPolynomial.eval (fun j => w (finSuccEquiv' i j)) (q b)
  have sub {z : Point d} (hz : z ∈ Metric.ball (atTime h 0) (R/4)) : dist z 0 < R/2 := by
    have hb := centerSmall (d := d) hp (hl.trans_le hrR)
    rw [Metric.mem_ball] at hz
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hz hb).trans_le (by linarith))
  have big {z : Point d} (hz : z ∈ Metric.ball (atTime h 0) (R/4)) : z ∈ Metric.ball 0 R :=
    (sub hz).trans (half_lt_self hR)
  obtain ⟨v,ha,ht,eq⟩ := hs h G f (fun _ _ _ => 0)
    (fun a b _ hz => (hRH (big hz)).1 a b)
    (fun a b z hz => hM (a,b) z (sub hz).le)
    (fun a z hz => Finset.analyticAt_fun_sum _ fun b _ => ((hRH (big hz)).2 a b).mul (polyAna i (q b) z))
    (fun _ _ _ _ => analyticAt_const)
  refine ⟨v,?_⟩
  intro x hx
  have hz := he x hx
  refine ⟨ha _ hz,fun a => ?_,?_⟩
  · simpa only [f,emb_apply,Equiv.symm_apply_apply,high,valJ] using eq _ hz a
  intro ex l el j
  let p : Plane d := fun k => emb i x (some k)
  have ep : emb i x = atTime h p := by
    funext k; cases k <;> simp [atTime,p,ex]
  have hp' : p ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hr] at hz ⊢
    intro k
    exact hz (some k)
  have e := timeWord i (component (ha _ hz) j) l
  rw [ep] at e
  exact e.trans (ht p hp' j ⟨l,el⟩)

lemma recover {I : Type} [Fintype I] (M : Mat N) (hu : IsUnit M.det)
    (B : Fin N → I → ℂ) (w : I → ℂ) (p u : Fin N → ℂ)
    (h : ∀ a, u a = (∑ b, M⁻¹ a b * p b) +
      ∑ j, (-(∑ b, M⁻¹ a b * B b j)) * w j) (a : Fin N) :
    M.mulVec u a + ∑ j, B a j * w j = p a := by
  let t := fun b => ∑ j, B b j * w j
  have eq : u = (M⁻¹).mulVec (p - t) := by
    funext r
    rw [h,Matrix.mulVec_sub,Pi.sub_apply,sub_eq_add_neg]
    congr 1
    simp only [Matrix.mulVec,dotProduct,t,neg_mul,Finset.sum_neg_distrib,Finset.mul_sum,
      Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  rw [eq,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,Matrix.one_mulVec,Pi.sub_apply]
  exact sub_add_cancel _ _

theorem solve : Spec.statement := by
  intro d N m hm i A U hu ha hn
  let M := lead i A
  have hM (a b) : AnalyticAt ℝ (fun x => M x a b) 0 :=
    analyticAt_const.mul ((Complex.conjCLE.analyticAt _).comp (ha (transverse m i) b a))
  have h0 : IsUnit (M 0) := by
    unfold Noncharacteristic at hn
    rw [axisSymbol,unitScale _ (by simp)] at hn
    exact (unitScale _ (by simp : (-1 : ℂ)^m ≠ 0)).mpr ((Matrix.isUnit_conjTranspose _).mpr hn)
  have hdet := (detAna M hM).continuousAt.eventually_ne ((Matrix.isUnit_iff_isUnit_det _).mp h0).ne_zero
  choose B hB eB using expandAdj i A ha
  choose H hH eH using fun a b => extend i _ (invAna M hM h0 a b)
  choose G hG eG using fun a j => extend i _
    (Finset.analyticAt_fun_sum Finset.univ fun b _ => (invAna M hM h0 a b).mul (hB b j)).neg
  have hnear := (eventually_mem_set.mpr hu).and (hdet.and ((eventually_all.mpr eB).and
    ((eventually_all.mpr fun a => eventually_all.mpr (eH a)).and
     (eventually_all.mpr fun a => eventually_all.mpr (eG a)))))
  obtain ⟨h,hp,V,ho,hc,hs,hv⟩ := uniformCap hm i G H hG hH hnear
  refine ⟨h,hp,V,ho,hc,fun _ hx => (hs hx).1,?_⟩
  intro q
  obtain ⟨v,he⟩ := hv q
  refine ⟨v ∘ emb i,fun x hx => ((he x hx).1.restrictScalars (𝕜 := ℝ)).comp ((emb i).analyticAt _),
    ?_,fun x hx => (he x hx).2.2⟩
  intro x hx j
  obtain ⟨_,hd,eb,eh,eg⟩ := hs hx
  obtain ⟨han,eq,_⟩ := he x hx
  rw [eb j v han]
  apply recover (M x) (isUnit_iff_ne_zero.mpr hd) (fun a b => B a b x)
    (valJ v (emb i x)) (fun a => MvPolynomial.eval (fun k => (x k : ℂ)) (q a)) (high m v (emb i x)) _ j
  intro a
  simpa only [eh,eg,Pi.neg_apply,Pi.mul_apply] using eq a

end FourVolumes.EQ01.AdjointCap
