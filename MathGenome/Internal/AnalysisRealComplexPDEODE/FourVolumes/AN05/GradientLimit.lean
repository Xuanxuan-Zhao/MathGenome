import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GradientLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RecursiveProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClipPotentials
import Mathlib.Algebra.QuadraticDiscriminant
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D04_WEIGHTS
noncomputable section
open TopologicalSpace Filter MeasureTheory
open scoped ContDiff Topology
namespace FourVolumes.AN05.Gradient
open Recursive
variable {n p : ℕ} {Ω : Opens (Cn n)} {T S M : Current Ω} {a b : Rep n}
  {u v : Cn n → ℝ} {K : Set (Cn n)}

lemma borelPotential (h : IsBorelProduct (fun z => ↑(u z)) T S) : PotentialProduct u T S := by
  refine ⟨h,?_⟩
  intro φ g hg
  obtain ⟨U,ho,hU,hs,hk⟩ := exists_open_between_and_isCompact_closure
    (compactSupport φ) Ω.isOpen (supportSub φ)
  let V : LocalOpen Ω := ⟨⟨U,ho⟩,hk,hs⟩
  obtain ⟨_,μ,hμ,he⟩ := h
  have hsub (I J) : tsupport (φ I J) ⊆ (V.val : Set _) :=
    (Set.subset_iUnion_of_subset I (Set.subset_iUnion (fun J => tsupport (φ I J)) J) :
      tsupport (φ I J) ⊆ testSupport φ).trans hU
  have hsub' (k : ℕ) (I J) : tsupport (scaleTest (g k) (hg.1 k) φ I J) ⊆ (V.val : Set _) := by
    apply Set.Subset.trans _ (hsub I J)
    apply closure_mono
    intro z hz
    change _ ≠ 0 at hz ⊢
    rw [scale_apply] at hz
    exact right_ne_zero_of_mul hz
  rw [he V φ hsub]
  simp_rw [fun k => hμ.2 V _ (hsub' k),CoefficientMass.evalWedge]
  refine tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
    tendsto_const_nhds.mul ?_
  let ν := μ Iᶜ Jᶜ V
  have : IsFiniteMeasure ν.variation := ⟨((hμ.1 _ _).1 V).1⟩
  obtain ⟨C,hC⟩ := hg.2.1
  apply VectorMeasure.tendsto_integral_of_dominated_convergence (bound := fun z => C * ‖φ I J z‖)
  · exact fun k => (scaleTest _ (hg.1 k) φ I J).continuous.aestronglyMeasurable
  · exact ((φ I J).continuous.integrable_of_hasCompactSupport
      (φ I J).hasCompactSupport).norm.const_mul _
  · intro k
    refine Eventually.of_forall fun z => ?_
    rw [scale_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    by_cases hz : z ∈ testSupport φ
    · exact mul_le_mul_of_nonneg_right (hC k z hz) (norm_nonneg _)
    simp [outside hz I J]
  refine Eventually.of_forall fun z => ?_
  simp_rw [scale_apply]
  by_cases hz : z ∈ testSupport φ
  · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hg.2.2 z hz)).mul
      tendsto_const_nhds
  simp [outside hz I J]

lemma subApprox {f g : ℕ → Cn n → ℝ} (hf : ApproxOn K u f) (hg : ApproxOn K v g) :
    ApproxOn K (u-v) (f-g) := by
  obtain ⟨C,hC⟩ := hf.2.1
  obtain ⟨D,hD⟩ := hg.2.1
  exact ⟨fun k => (hf.1 k).sub (hg.1 k),⟨C+D,fun k z hz =>
    (abs_sub _ _).trans (add_le_add (hC k z hz) (hD k z hz))⟩,
    fun z hz => (hf.2.2 z hz).sub (hg.2.2 z hz)⟩

lemma mulApprox {f g : ℕ → Cn n → ℝ} (hf : ApproxOn K u f) (hg : ApproxOn K v g) :
    ApproxOn K (u*v) (f*g) := by
  obtain ⟨C,hC⟩ := hf.2.1
  obtain ⟨D,hD⟩ := hg.2.1
  refine ⟨fun k => (hf.1 k).mul (hg.1 k),⟨C*D,fun k z hz => ?_⟩,
    fun z hz => (hf.2.2 z hz).mul (hg.2.2 z hz)⟩
  simp only [Pi.mul_apply,abs_mul]
  exact mul_le_mul (hC k z hz) (hD k z hz) (abs_nonneg _) ((abs_nonneg _).trans (hC k z hz))

def Approximable (Ω : Opens (Cn n)) (u : Cn n → ℝ) :=
  ∀ K, IsCompact K → K ⊆ (Ω : Set _) → ∃ g, ApproxOn K u g

lemma approxVal (ha : Valid Ω a) : Approximable Ω (val a) := by
  intro K hk hs
  obtain ⟨f,hf,-⟩ := approx hk hs ha.1
  obtain ⟨g,hg,-⟩ := approx hk hs ha.2
  exact ⟨_,subApprox hf hg⟩

lemma approxMul (ha : Valid Ω a) (hb : Valid Ω b) : Approximable Ω (val a * val b) := by
  intro K hk hs
  obtain ⟨f,hf⟩ := approxVal ha K hk hs
  obtain ⟨g,hg⟩ := approxVal hb K hk hs
  exact ⟨_,mulApprox hf hg⟩

lemma weightEq (hu : Approximable Ω u) (h : IsBorelProduct (fun z => ↑(u z)) T S) :
    weight u T = S := by
  have hw := borelPotential (S := weight u T) (u := u) (Classical.epsilon_spec ⟨S,h⟩)
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨g,hg⟩ := hu _ (compactSupport φ) (supportSub φ)
  exact tendsto_nhds_unique (hw.2 φ g hg) ((borelPotential h).2 φ g hg)

lemma prodSpec (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    {us : List (Cn n → ℝ)} (hp : p + us.length ≤ n) (hu : ∀ u ∈ us, BoundedPSH Ω u) :
    RecursiveProduct T us (product T us) :=
  Classical.epsilon_spec (recursiveExists hn ht hc us hp hu).1.exists

lemma formula (S : Current Ω) (a b : Rep n) : Formula S a b (grad S a b) := by
  obtain ⟨R,hR⟩ := Currents.existsDDc (weight (val a * val b) S)
  apply Classical.epsilon_spec
  refine ⟨(2 : ℂ)⁻¹ • (R - term S a b - term S b a),fun φ => ?_⟩
  simp [hR,div_eq_mul_inv,mul_comm]

lemma measurableVal (ha : Valid Ω a) :
    Measurable ((Ω : Set _).domRestrict (fun z => (val a z : ℂ))) := by
  simp only [val,Pi.sub_apply,Complex.ofReal_sub]
  exact (borel ha.1).1.sub (borel ha.2).1

lemma weighted (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hu : Approximable Ω u)
    (hm : Measurable ((Ω : Set _).domRestrict (fun z => (u z : ℂ)))) :
    PotentialProduct u T (weight u T) := by
  apply borelPotential
  apply Classical.epsilon_spec
  have hb : LocallyBoundedBorel Ω (fun z => ↑(u z)) := by
    refine ⟨hm,fun K hk hs => ?_⟩
    obtain ⟨g,hg,⟨C,hC⟩,hl⟩ := hu _ hk hs
    refine ⟨C,fun z hz => ?_⟩
    simpa using le_of_tendsto (hl z hz).abs (Eventually.of_forall fun k => hC k z hz)
  obtain ⟨W,hW,-⟩ := CoefficientMass.borelMultiplication hn ht _ hb
  exact ⟨W,hW⟩

theorem construction_conditional : Construction := by
  intro n hn Ω p T ht hc
  refine ⟨fun _ => prodSpec hn ht hc,fun a b ha hb =>
    ⟨weighted hn ht (approxVal ha) (measurableVal ha),weighted hn ht (approxMul ha hb) ?_⟩⟩
  simp only [Pi.mul_apply,Complex.ofReal_mul]
  exact (measurableVal ha).mul (measurableVal hb)

variable {us : List (PotentialSequence n)} {x y : Path n}

lemma stageBound {u : PotentialSequence n} (h : Regular Ω u) (k : ℕ) :
    BoundedPSH Ω (u.1 k) := by
  refine ⟨h.1.1 k,fun K hk hs => ?_⟩
  simpa only [Real.norm_eq_abs] using hk.exists_bound_of_continuousOn
    ((h.2 k).continuousOn.mono hs)

lemma stageValid (h : SmoothPath Ω x) (k : ℕ) : Valid Ω (stage x k) :=
  ⟨stageBound h.1 k,stageBound h.2 k⟩

lemma limitValid (h : SmoothPath Ω x) : Valid Ω (limit x) :=
  ⟨h.1.1.2.1,h.2.1.2.1⟩

lemma prodEq (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    {fs : List (Cn n → ℝ)} (hp : p + fs.length ≤ n) (hu : ∀ u ∈ fs, BoundedPSH Ω u)
    (h : RecursiveProduct T fs S) : product T fs = S :=
  (recursiveExists hn ht hc fs hp hu).1.unique (prodSpec hn ht hc hp hu) h

lemma weightLimit (hw : Expected.continuousWeights) (hn : 1 ≤ n)
    (ht : PositiveCurrent p T) (hc : ClosedCurrent T) (hp : p + us.length ≤ n)
    (hu : ∀ u ∈ us, Regular Ω u) {m : ℕ} (f : Fin m → PotentialSequence n)
    (hf : ∀ i, Regular Ω (f i)) (F : (Fin m → ℝ) → ℝ) (hF : Continuous F)
    (hk : ∀ k, Approximable Ω (fun z => F (fun i => (f i).1 k z)))
    (hl : Approximable Ω (fun z => F (fun i => (f i).2 z))) :
    weakCurrentLimit (fun k => weight (fun z => F (fun i => (f i).1 k z))
      (product T (us.map (fun u => u.1 k)))) atTop
      (weight (fun z => F (fun i => (f i).2 z)) (product T (us.map Prod.snd))) := by
  obtain ⟨A,W,R,M,hA,hR,hW,hM,_,hlim⟩ :=
    hw hn ht hc us hp (fun u h => (hu u h).1) f (fun i => (hf i).1) F hF
  have e (k) : product T (us.map (fun u => u.1 k)) = A k := by
    apply prodEq hn ht hc (by simpa) _ (hA k)
    intro v hv
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp hv
    exact stageBound (hu u h) k
  have l : product T (us.map Prod.snd) = R := by
    apply prodEq hn ht hc (by simpa) _ hR
    intro v hv
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp hv
    exact (hu u h).1.2.1
  simp_rw [e,l,fun k => weightEq (hk k) (hW k),weightEq hl hM]
  exact hlim

lemma prodCons (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    {fs : List (Cn n → ℝ)} (hp : p + fs.length + 1 ≤ n)
    (hu : ∀ u ∈ fs, BoundedPSH Ω u) (hv : BoundedPSH Ω v) :
    product T (v :: fs) = product (product T fs) [v] := by
  have h := prodSpec hn ht hc (us := fs) (by omega) hu
  obtain ⟨hr,hcl⟩ := (recursiveExists hn ht hc fs (by omega) hu).2 _ h
  apply prodEq hn ht hc (by simp; omega) (by rw [List.forall_mem_cons]; exact ⟨hv,hu⟩)
  have H := prodSpec hn hr hcl (us := [v]) (by simpa) (by simp [hv])
  simp only [RecursiveProduct] at H ⊢
  obtain ⟨_,M,rfl,hM,e⟩ := H
  exact ⟨_,M,h,hM,e⟩

lemma singleLimit (hw : Expected.continuousWeights) (hn : 1 ≤ n)
    (ht : PositiveCurrent p T) (hc : ClosedCurrent T) (hp : p + us.length + 1 = n)
    (hu : ∀ u ∈ us, Regular Ω u) (hx : SmoothPath Ω x)
    {v : PotentialSequence n} (hv : Regular Ω v) :
    weakCurrentLimit (fun k => weight (val (stage x k))
      (product (product T (us.map (fun u => u.1 k))) [v.1 k])) atTop
      (weight (val (limit x)) (product (product T (us.map Prod.snd)) [v.2])) := by
  have h : ∀ u ∈ v :: us, Regular Ω u := by rw [List.forall_mem_cons]; exact ⟨hv,hu⟩
  have H := weightLimit hw hn ht hc (us := v :: us) (by simp; omega) h
    ![x.1,x.2] (by intro i; fin_cases i; exact hx.1; exact hx.2)
    (fun w => w 0 - w 1) (by fun_prop)
    (fun k => approxVal (stageValid hx k)) (approxVal (limitValid hx))
  have e (k) : ∀ u ∈ us.map (fun u => u.1 k), BoundedPSH Ω u := by
    intro u h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact stageBound (hu w hw) k
  have l : ∀ u ∈ us.map Prod.snd, BoundedPSH Ω u := by
    intro u h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact (hu w hw).1.2.1
  simp_rw [List.map_cons,fun k => prodCons hn ht hc (by simp; omega) (e k) (stageBound hv k),
    prodCons hn ht hc (by simp; omega) l hv.1.2.1] at H
  exact H

theorem convergence_conditional (hw : Expected.continuousWeights) : Convergence := by
  intro n hn Ω p T ht hc us hp hu x y hx hy φ
  have hterm (a b : Path n) (ha : SmoothPath Ω a) (hb : SmoothPath Ω b) :
      Tendsto (fun k => term (product T (us.map (fun u => u.1 k))) (stage a k) (stage b k) φ)
        atTop (𝓝 (term (product T (us.map Prod.snd)) (limit a) (limit b) φ)) :=
    (singleLimit hw hn ht hc hp hu ha hb.1 φ).sub (singleLimit hw hn ht hc hp hu ha hb.2 φ)
  have H := weightLimit hw hn ht hc (us := us) (by omega) hu
    ![x.1,x.2,y.1,y.2] (by intro i; fin_cases i; exact hx.1; exact hx.2; exact hy.1; exact hy.2)
    (fun w => (w 0 - w 1) * (w 2 - w 3)) (by fun_prop)
    (fun k => approxMul (stageValid hx k) (stageValid hy k))
    (approxMul (limitValid hx) (limitValid hy)) (dd φ)
  simp_rw [fun (R : Current Ω) a b => formula R a b φ]
  exact ((H.sub (hterm x y hx hy)).sub (hterm y x hy hx)).div_const _

lemma linearWeight {w : Cn n → ℝ} {U V W : Current Ω}
    (hu : Approximable Ω u) (hv : Approximable Ω v)
    (hU : PotentialProduct u S U) (hV : PotentialProduct v S V) (hW : PotentialProduct w S W)
    (r t : ℝ) (he : Set.EqOn w (r • u + t • v) Ω) :
    W = r • U + t • V := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨f,hf⟩ := hu _ (compactSupport φ) (supportSub φ)
  obtain ⟨g,hg⟩ := hv _ (compactSupport φ) (supportSub φ)
  obtain ⟨C,hC⟩ := hf.2.1
  obtain ⟨D,hD⟩ := hg.2.1
  let l := fun k z => r * f k z + t * g k z
  have hl : ApproxOn (testSupport φ) w l := by
    refine ⟨fun k => (contDiff_const.mul (hf.1 k)).add (contDiff_const.mul (hg.1 k)),
      ⟨|r| *C+|t| *D,fun k z hz => ?_⟩,fun z hz => ?_⟩
    · apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hC k z hz) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hD k z hz) (abs_nonneg _))
    rw [he (supportSub φ hz)]
    exact ((hf.2.2 z hz).const_mul r).add ((hg.2.2 z hz).const_mul t)
  refine tendsto_nhds_unique (hW.2 φ l hl) (((hU.2 φ f hf).const_smul r).add
    ((hV.2 φ g hg).const_smul t) |>.congr ?_)
  intro k
  rw [← S.map_smul_of_tower,← S.map_smul_of_tower,← map_add]
  congr 1
  funext I J
  apply TestFunction.ext
  intro z
  simp [scale_apply,l,Complex.real_smul]
  ring

variable (hn : 1 ≤ n) (ht : PositiveCurrent (n-1) S) (hc : ClosedCurrent S)
include hn ht hc

lemma singleFacts (hu : BoundedPSH Ω u) :
    PositiveCurrent n (product S [u]) ∧ ClosedCurrent (product S [u]) ∧
    ∀ φ, product S [u] φ = weight u S (dd φ) := by
  have h := prodSpec hn ht hc (us := [u]) (by simp; omega) (by simp [hu])
  have H := (recursiveExists hn ht hc [u] (by simp; omega) (by simp [hu])).2 _ h
  rw [show n-1+[u].length = n by simp; omega] at H
  simp only [RecursiveProduct] at h
  obtain ⟨R,M,rfl,hM,h⟩ := h
  have e : Approximable Ω u := by
    intro K hk hs
    obtain ⟨f,hf,-⟩ := approx hk hs hu
    exact ⟨f,hf⟩
  rw [weightEq e hM.1]
  exact ⟨H.1,H.2,h⟩

lemma valWeight (ha : Valid Ω a) : PotentialProduct (val a) S (weight (val a) S) :=
  ((construction_conditional hn ht hc).2 a a ha ha).1

lemma diffAction (ha : Valid Ω a) (φ : TestForm Ω) :
    product S [a.1] φ - product S [a.2] φ = weight (val a) S (dd φ) := by
  rw [(singleFacts hn ht hc ha.1).2.2,(singleFacts hn ht hc ha.2).2.2]
  obtain ⟨f,hf,-⟩ := approx (compactSupport (dd φ)) (supportSub (dd φ)) ha.1
  obtain ⟨g,hg,-⟩ := approx (compactSupport (dd φ)) (supportSub (dd φ)) ha.2
  have h (u) (hu : BoundedPSH Ω u) : PotentialProduct u S (weight u S) := by
    obtain ⟨M,hM⟩ := potential ht hu
    exact borelPotential (Classical.epsilon_spec ⟨M,hM.1⟩)
  refine tendsto_nhds_unique (((h _ ha.1).2 _ f hf).sub ((h _ ha.2).2 _ g hg))
    (((valWeight hn ht hc ha).2 _ _ (subApprox hf hg)).congr ?_)
  intro k
  rw [← map_sub]
  congr 1
  funext I J
  apply TestFunction.ext
  intro z
  simp [scale_apply,sub_mul]

lemma termLimit (ha : Valid Ω a) (hb : Valid Ω b) (φ : TestForm Ω)
    {f : ℕ → Cn n → ℝ} (hf : ApproxOn (testSupport φ) (val a) f) :
    Tendsto (fun k => weight (val b) S (dd (scaleTest (f k) (hf.1 k) φ))) atTop
      (𝓝 (term S a b φ)) := by
  have h (u) (hu : BoundedPSH Ω u) :=
    (weighted hn (singleFacts hn ht hc hu).1 (approxVal ha) (measurableVal ha)).2 φ f hf
  exact ((h _ hb.1).sub (h _ hb.2)).congr fun k => diffAction hn ht hc hb _

omit hn ht hc in
lemma symmetry (S : Current Ω) (a b : Rep n) : grad S a b = grad S b a := by
  apply ContinuousLinearMap.ext
  intro φ
  rw [formula,formula S b a,mul_comm (val a)]
  ring

lemma linear {c d : Rep n} (ha : Valid Ω a) (hb : Valid Ω b) (hC : Valid Ω c)
    (hD : Valid Ω d) (r t : ℝ) (he : Set.EqOn (val d) (r • val a + t • val c) Ω) :
    grad S d b = r • grad S a b + t • grad S c b := by
  have e {p} {T : Current Ω} (hT : PositiveCurrent p T) :
      weight (val d) T = r • weight (val a) T + t • weight (val c) T :=
    linearWeight (approxVal ha) (approxVal hC)
      (weighted hn hT (approxVal ha) (measurableVal ha))
      (weighted hn hT (approxVal hC) (measurableVal hC))
      (weighted hn hT (approxVal hD) (measurableVal hD)) r t he
  have m := linearWeight (approxMul ha hb) (approxMul hC hb)
    ((construction_conditional hn ht hc).2 a b ha hb).2
    ((construction_conditional hn ht hc).2 c b hC hb).2
    ((construction_conditional hn ht hc).2 d b hD hb).2 r t (by
      intro z hz
      simp only [Pi.mul_apply,he hz,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring)
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨f,hf⟩ := approxVal hb _ (compactSupport φ) (supportSub φ)
  have k := termLimit hn ht hc hb hD φ hf
  rw [e ht] at k
  have eq : term S b d φ = r • term S b a φ + t • term S b c φ :=
    tendsto_nhds_unique k (((termLimit hn ht hc hb ha φ hf).const_smul r).add
      ((termLimit hn ht hc hb hC φ hf).const_smul t))
  simp only [add_apply,smul_apply,formula S d b φ,formula S a b φ,formula S c b φ,
    eq,currentDDcAction,m]
  simp only [term,sub_apply,e (singleFacts hn ht hc hb.1).1,
    e (singleFacts hn ht hc hb.2).1,add_apply,smul_apply,Complex.real_smul]
  ring

open FormCalculus FormCalculus.localRep
omit hn ht hc in
lemma ddSupport (φ : TestForm Ω) : testSupport (dd φ) ⊆ testSupport φ := by
  have hclosed := (compactSupport φ).isClosed
  refine Set.iUnion_subset fun I => Set.iUnion_subset fun J => closure_minimal ?_ hclosed
  intro z hz
  by_contra h
  let V : Opens (Cn n) := ⟨(testSupport φ)ᶜ,hclosed.isOpen_compl⟩
  have hr : localRep V (realize (0 : TestForm Ω)) φ :=
    fun i j x hx => (outside hx i j).symm
  have h0 : localRep V (realize (0 : TestForm Ω)) (0 : TestForm Ω) := fun _ _ _ _ => rfl
  apply hz
  rw [ddDC]
  change realize (D Ω (C Ω φ)) I J z = 0
  rw [← hr.dc.d I J (show z ∈ V from h),h0.dc.d I J (show z ∈ V from h),map_zero,map_zero]
  rfl

omit hn ht hc in
lemma zeroWeight (h : PotentialProduct u T S) (φ : TestForm Ω)
    (he : ∀ z ∈ testSupport φ, u z = 0) : S φ = 0 := by
  have hf : ApproxOn (testSupport φ) u (fun _ _ => 0) :=
    ⟨fun _ => contDiff_const,⟨0,by simp⟩,fun z hz => by rw [he z hz]; exact tendsto_const_nhds⟩
  refine tendsto_nhds_unique (h.2 φ _ hf) (tendsto_const_nhds.congr fun k => ?_)
  have e : scaleTest (fun _ => 0) (hf.1 k) φ = 0 := by
    funext I J
    apply TestFunction.ext
    intro z
    simp [scale_apply]
  rw [e,map_zero]

lemma locality (ha : Valid Ω a) (hb : Valid Ω b) (φ : TestForm Ω)
    (h : Disjoint (testSupport φ) (tsupport (val a))) : grad S a b φ = 0 := by
  have he : ∀ z ∈ testSupport φ, val a z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp h hz)
  have h1 (u) (hu : BoundedPSH Ω u) := zeroWeight
    (weighted hn (singleFacts hn ht hc hu).1 (approxVal ha) (measurableVal ha)) φ he
  have h2 := zeroWeight ((construction_conditional hn ht hc).2 a b ha hb).2 (dd φ)
    (fun z hz => by simp [he z (ddSupport φ hz)])
  obtain ⟨f,hf⟩ := approxVal hb _ (compactSupport φ) (supportSub φ)
  have h3 : term S b a φ = 0 := by
    refine tendsto_nhds_unique (termLimit hn ht hc hb ha φ hf)
      (tendsto_const_nhds.congr fun k => Eq.symm ?_)
    apply zeroWeight (valWeight hn ht hc ha)
    intro z hz
    apply he z
    apply Set.iUnion_mono (fun I => Set.iUnion_mono (fun J => closure_mono ?_)) (ddSupport _ hz)
    intro y hy
    change _ ≠ 0 at hy ⊢
    rw [scale_apply] at hy
    exact right_ne_zero_of_mul hy
  rw [formula,currentDDcAction,show weight _ _ _ = _ from h2,h3]
  simp [term,h1 _ hb.1,h1 _ hb.2]

omit hn ht hc
open scoped ComplexConjugate
open StrongCone Finset
lemma derivMul {f g : Cn n → ℂ} {z : Cn n} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : Cn n) :
    lineDeriv ℝ (fun x => f x * g x) z v =
      lineDeriv ℝ f z v * g z + f z * lineDeriv ℝ g z v := by
  have h := (hf.hasFDerivAt.hasLineDerivAt v)
  have k := (hg.hasFDerivAt.hasLineDerivAt v)
  unfold HasLineDerivAt at h k
  unfold lineDeriv
  rw [h.deriv,k.deriv]
  simpa using! (h.mul k).deriv

lemma squareEntry (hu : ContDiffOn ℝ ∞ u Ω) {z} (hz : z ∈ Ω) (j k : Fin n) :
    partialZ j (partialZBar k (fun x => ((u x * u x : ℝ) : ℂ))) z =
    2 * (partialZ j (fun x => ↑(u x)) z * conj (partialZ k (fun x => ↑(u x)) z) +
      (u z : ℂ) * partialZ j (partialZBar k (fun x => ↑(u x))) z) := by
  let f := fun x => (u x : ℂ)
  have hf : ContDiffOn ℝ ∞ f Ω := Complex.ofRealCLM.contDiff.comp_contDiffOn hu
  have hd (x) (hx : x ∈ Ω) := (hf.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt
    (by simp)
  have e : partialZBar k (fun x => ((u x * u x : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun x => 2 * f x * partialZBar k f x
      := by
    filter_upwards [Ω.isOpen.mem_nhds hz] with x hx
    simp only [Complex.ofReal_mul]
    change partialZBar k (fun x => f x * f x) x = _
    simp only [partialZBar,partialX,partialY,derivMul (hd x hx) (hd x hx)]
    ring
  have hk := ((smoothZ hf k).2.contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have hr (v : Cn n) : conj (lineDeriv ℝ f z v) = lineDeriv ℝ f z v := by
    have H : HasDerivAt (fun t : ℝ => u (z + t • v)) (fderiv ℝ u z v) 0 :=
      ((hu.contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v
    change conj (deriv (fun t : ℝ => (u (z + t • v) : ℂ)) 0) = _
    rw [H.ofReal_comp.deriv,Complex.conj_ofReal]
    exact H.ofReal_comp.deriv.symm
  have eb : conj (partialZ k f z) = partialZBar k f z := by
    simp [partialZ,partialZBar,partialX,partialY,hr,map_ofNat]
  change _ = 2 * (partialZ j f z * conj (partialZ k f z) + f z * partialZ j (partialZBar k f) z)
  rw [eb]
  have ht : DifferentiableAt ℝ (fun x => 2 * f x) z := (differentiableAt_const (2 : ℂ)).mul (hd z hz)
  have h2 : DifferentiableAt ℝ (fun _ : Cn n => (2 : ℂ)) z := differentiableAt_const _
  have h0 (v : Cn n) : lineDeriv ℝ (fun _ : Cn n => (2 : ℂ)) z v = 0 := by simp [lineDeriv]
  simp only [partialZ,partialX,partialY,e.lineDeriv_eq,derivMul ht hk,derivMul h2 (hd z hz),h0]
  ring

def energyForm (u : Cn n → ℝ) : FunctionForm n :=
  fun I J z => (2 : ℂ)⁻¹ * hessianForm (u*u) I J z - u z * hessianForm u I J z

lemma energyDegree : HasBidegree 1 1 (energyForm u) := by
  intro I J h
  by_contra e
  have h0 (v : Cn n → ℝ) : hessianForm v I J = 0 := by
    by_contra hv
    exact e (hessDegree v I J hv)
  apply h
  funext z
  simp [energyForm,h0]

lemma energySmooth (hu : ContDiffOn ℝ ∞ u Ω) : SmoothFormOn Ω (energyForm u) :=
  fun I J => (contDiffOn_const.mul ((smoothHessian (u := u*u) (hu.mul hu)).2 I J)).sub
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hu).mul ((smoothHessian hu).2 I J))

lemma energyEq (hu : ContDiffOn ℝ ∞ u Ω) {z} (hz : z ∈ Ω) :
    formAt (energyForm u) z = formAt (pairForm u) z := by
  have ew (a b : Form n) : formWedge a b = w a b := rfl
  change (2 : ℂ)⁻¹ • (∑ j, ∑ k, (Complex.I * partialZ j
    (partialZBar k (fun x => ((u x * u x : ℝ) : ℂ))) z) • w (dz j) (dzBar k)) -
    (u z : ℂ) • (∑ j, ∑ k, (Complex.I * partialZ j
    (partialZBar k (fun x => (u x : ℂ))) z) • w (dz j) (dzBar k)) =
      positivePair (fun j => partialZ j (fun x => (u x : ℂ)) z)
  simp only [positivePair,ew,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_sum,smul_smul,← sum_sub_distrib,squareEntry hu hz]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← sub_smul]
  congr 1
  ring

abbrev multTest (u : Cn n → ℝ) (φ : TestForm Ω) :=
  act (scalar (fun z => ↑(u z))) φ

lemma multAt (hu : ContDiffOn ℝ ∞ u Ω) (φ : TestForm Ω) (z) :
    testAt (multTest u φ) z = (u z : ℂ) • testAt φ z := by
  funext I J
  unfold testAt multTest
  rw [actScalar]
  exact mult_apply (Complex.ofRealCLM.contDiff.comp_contDiffOn hu) _ _

lemma smoothWeight (hu : ContDiffOn ℝ ∞ u Ω) (h : PotentialProduct u T S) (φ : TestForm Ω) :
    S φ = T (multTest u φ) := by
  obtain ⟨g,hg,he⟩ := extension (compactSupport φ) (supportSub φ) hu
  obtain ⟨C,hC⟩ := (compactSupport φ).exists_bound_of_continuousOn
    (hg.continuous.continuousOn)
  have ha : ApproxOn (testSupport φ) u (fun _ => g) :=
    ⟨fun _ => hg,⟨C,fun _ z hz => by simpa using hC z hz⟩,
      fun z hz => by simp only [(he z hz).eq_of_nhds,tendsto_const_nhds]⟩
  refine tendsto_nhds_unique (h.2 φ _ ha) (tendsto_const_nhds.congr fun k => ?_)
  congr 1
  funext I J
  apply TestFunction.ext
  intro z
  rw [scale_apply,show multTest u φ I J z = (u z : ℂ) * φ I J z from
    congrFun (congrFun (multAt hu φ z) I) J]
  by_cases h : z ∈ testSupport φ
  · rw [(he z h).eq_of_nhds]
  simp [outside h I J]

lemma energyAct (hu : ContDiffOn ℝ ∞ u Ω) (φ : TestForm Ω) :
    act (energyForm u) φ = (2 : ℂ)⁻¹ • act (hessianForm (u*u)) φ -
      act (hessianForm u) (multTest u φ) := by
  funext I J
  apply TestFunction.ext
  intro z
  have H : testAt (act (energyForm u) φ) z =
      (2 : ℂ)⁻¹ • testAt (act (hessianForm (u*u)) φ) z -
        testAt (act (hessianForm u) (multTest u φ)) z := by
    rw [actAt (energySmooth hu),actAt (smoothHessian (u := u*u) (hu.mul hu)).2,
      actAt (smoothHessian hu).2,multAt hu]
    have ew (a b : Form n) : formWedge a b = w a b := rfl
    rw [show formAt (energyForm u) z = (2 : ℂ)⁻¹ • formAt (hessianForm (u*u)) z -
      (u z : ℂ) • formAt (hessianForm u) z from rfl]
    simp only [ew,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
  exact congrFun (congrFun H I) J

include hn ht hc
lemma smoothGrad (ha : Valid Ω a) (hs : ContDiffOn ℝ ∞ (val a) Ω) (φ : TestForm Ω) :
    grad S a a φ = S (act (energyForm (val a)) φ) := by
  have h (u) (hu : BoundedPSH Ω u) :=
    smoothWeight hs (weighted hn (singleFacts hn ht hc hu).1 (approxVal ha) (measurableVal ha)) φ
  have hterm : term S a a φ = S (act (hessianForm (val a)) (multTest (val a) φ)) := by
    simp only [term,sub_apply,h _ ha.1,h _ ha.2,diffAction hn ht hc ha,
      smoothWeight hs (valWeight hn ht hc ha)]
    exact smoothParts ht hc hs _
  have hsq : ContDiffOn ℝ ∞ (val a * val a) Ω := hs.mul hs
  rw [formula,hterm,currentDDcAction,
    smoothWeight hsq ((construction_conditional hn ht hc).2 a a ha ha).2,
    energyAct hs,map_sub,map_smul]
  unfold multTest
  rw [smoothParts ht hc hsq]
  simp only [smul_eq_mul]
  ring

lemma smoothPositive (ha : Valid Ω a) (hs : ContDiffOn ℝ ∞ (val a) Ω) :
    PositiveCurrent n (grad S a a) := by
  have hp : n-1 < n := by omega
  have e : n-1+1 = n := by omega
  refine ⟨⟨le_rfl,le_rfl,fun φ => ?_⟩,fun φ hφ => ?_⟩
  · rw [smoothGrad hn ht hc ha hs,smoothGrad hn ht hc ha hs]
    simpa only [e] using actPair hp ht (energyDegree (u := val a)) φ
  rw [smoothGrad hn ht hc ha hs]
  apply actPositive hp ht energyDegree (energySmooth hs) (by rwa [e])
  intro z hz
  rw [energyEq hs (supportSub φ hz)]
  refine ⟨1,fun _ => 1,fun _ _ j => partialZ j (fun x => ↑(val a x)) z,fun _ => zero_le_one,?_⟩
  simp only [Fin.sum_univ_one,Complex.ofReal_one,one_smul,onePair]
  rfl

omit hn ht hc
variable {V : Opens (Cn n)} {R : Current V}

lemma testExt {φ ψ : TestForm Ω} (h : ∀ z, testAt φ z = testAt ψ z) : φ = ψ := by
  funext I J
  exact TestFunction.ext fun z => congrFun (congrFun (h z) I) J

lemma partAt {φ : TestForm Ω} {ψ : TestForm V} (e : ∀ z, testAt φ z = testAt ψ z)
    (k : ℕ) (z) : testAt (typePart k k φ) z = testAt (typePart k k ψ) z := by
  funext I J
  simp only [testAt,typePart]
  split
  · exact congrFun (congrFun (e z) I) J
  rfl

lemma restrictExists (hv : V ≤ Ω) (ht : PositiveCurrent p T) (hc : ClosedCurrent T) :
    ∃ R : Current V, RestrictsCurrent T R ∧ PositiveCurrent p R ∧ ClosedCurrent R := by
  let L : TestForm V →L[ℂ] TestForm Ω := {
    toFun := fun φ I J => TestFunction.monoCLM ℂ (φ I J)
    map_add' := by intros; funext I J; exact map_add (TestFunction.monoCLM ℂ) _ _
    map_smul' := by intros; funext I J; exact map_smul (TestFunction.monoCLM ℂ) _ _
    cont := by
      refine continuous_pi fun I => continuous_pi fun J => ?_
      exact (TestFunction.monoCLM ℂ : SmoothTest V ℂ →L[ℂ] SmoothTest Ω ℂ).continuous.comp
        ((continuous_apply J).comp (continuous_apply I)) }
  have e (φ : TestForm V) (z) : testAt (L φ) z = testAt φ z := by
    funext I J
    change (TestFunction.monoCLM ℂ (φ I J) : SmoothTest Ω ℂ) z = _
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,hv⟩]
    rfl
  refine ⟨T.comp L,?_,⟨⟨ht.1.1,ht.1.2.1,?_⟩,?_⟩,?_⟩
  · intro φ ψ h
    exact congrArg T (testExt fun z => (e φ z).trans (h z).symm)
  · intro φ
    exact (ht.1.2.2 (L φ)).trans (congrArg T (testExt fun z =>
      (partAt (e φ) _ z).trans (e _ z).symm))
  · intro φ hφ
    apply ht.2 (L φ)
    constructor
    · intro I J h
      apply hφ.1 I J
      intro he
      apply h
      change (TestFunction.monoCLM ℂ (φ I J) : SmoothTest Ω ℂ) = 0
      rw [he,map_zero]
    intro z hz
    change StronglyPositive _ (testAt (L φ) z)
    rw [e]
    by_cases h : z ∈ V
    · exact hφ.2 z h
    refine ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    rw [Finset.sum_of_isEmpty]
    exact funext fun I => funext fun J => outside (fun hz => h (supportSub φ hz)) I J
  intro φ
  change T (L _) = _
  refine Eq.trans (congrArg T (show L (testDel φ + testDelBar φ) =
    testDel (L φ) + testDelBar (L φ) from ?_)) (hc _)
  rw [← splitD,← splitD]
  apply testExt
  intro z
  rw [e,splitD,splitD,delP,barB',delP,barB']
  have h₁ : localRep ⊤ (realize (L φ)) (L φ) := fun _ _ _ _ => rfl
  have h₂ : localRep ⊤ (realize (L φ)) φ := fun I J z _ => congrFun (congrFun (e φ z) I) J
  funext I J
  exact (h₂.d I J (show z ∈ (⊤ : Opens (Cn n)) from trivial)).symm.trans (h₁.d I J trivial)

lemma localWeight (hu : Approximable V u) (hT : RestrictsCurrent T R)
    {Q : Current V} (h : PotentialProduct u T M) (h' : PotentialProduct u R Q) :
    RestrictsCurrent M Q := by
  intro φ ψ e
  have es : testSupport ψ = testSupport φ := by
    exact congrArg (fun f : FunctionForm n => ⋃ I, ⋃ J, tsupport (f I J))
      (show realize ψ = realize φ by
        funext I J z; exact congrFun (congrFun (e z) I) J)
  obtain ⟨g,hg⟩ := hu _ (compactSupport φ) (supportSub φ)
  have hg' : ApproxOn (testSupport ψ) u g := es.symm ▸ hg
  refine tendsto_nhds_unique (h'.2 φ g hg) ((h.2 ψ g hg').congr ?_)
  intro k
  symm
  apply hT
  intro z
  funext I J
  simp only [testAt,scale_apply]
  rw [show ψ I J z = φ I J z from congrFun (congrFun (e z) I) J]

lemma validRestrict (hv : V ≤ Ω) (ha : Valid Ω a) : Valid V a := by
  have h (u) (hu : BoundedPSH Ω u) : BoundedPSH V u :=
    ⟨Clip.restrict hu.1 V.isOpen hv,fun K hk hs => hu.2 K hk (hs.trans hv)⟩
  exact ⟨h _ ha.1,h _ ha.2⟩

include hn ht hc
lemma localGrad (hv : V ≤ Ω) (hR : PositiveCurrent (n-1) R) (hcl : ClosedCurrent R)
    (hT : RestrictsCurrent S R) (ha : Valid Ω a) : RestrictsCurrent (grad S a a) (grad R a a) := by
  have hb := validRestrict hv ha
  have h (u) (hu : BoundedPSH Ω u) (hv' : BoundedPSH V u) :
      RestrictsCurrent (weight (val a) (product S [u])) (weight (val a) (product R [u])) := by
    apply localWeight (approxVal hb) _
      (weighted hn (singleFacts hn ht hc hu).1 (approxVal ha) (measurableVal ha))
      (weighted hn (singleFacts hn hR hcl hv').1 (approxVal hb) (measurableVal hb))
    exact recursiveLocal hn hv ht hc hR hcl hT [u] [u] (by simp; omega) (by simp [hu])
      (by simp [hv']) (.cons (fun _ _ => rfl) .nil) _ _
      (prodSpec hn ht hc (by simp; omega) (by simp [hu]))
      (prodSpec hn hR hcl (by simp; omega) (by simp [hv']))
  have m := localWeight (approxMul hb hb) hT
    ((construction_conditional hn ht hc).2 a a ha ha).2
    ((construction_conditional hn hR hcl).2 a a hb hb).2
  intro φ ψ e
  rw [formula,formula,currentDDcAction,currentDDcAction]
  simp only [term,sub_apply,h _ ha.1 hb.1 φ ψ e,h _ ha.2 hb.2 φ ψ e,
    m _ _ (ddNatural e)]

omit hn ht hc
open Regularization in
lemma regularPath (hk : IsCompact (closure (V : Set (Cn n)))) (hs : closure (V : Set (Cn n)) ⊆ (Ω : Set (Cn n)))
    (hu : BoundedPSH Ω u) : ∃ f, Regular V (f,u) := by
  obtain ⟨ρ,hρ⟩ := radialKernel n
  let U := fun z => (u z : EReal)
  have hfin : ∀ x ∈ Ω, ∃ a ∈ connectedComponentIn (Ω : Set _) x, U a ≠ ⊥ :=
    fun x hx => ⟨x,mem_connectedComponentIn hx,EReal.coe_ne_bot _⟩
  obtain ⟨d,hd,hpos,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hl : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall hpos⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (small Ω.isOpen hk hs))
  let e := fun k : ℕ => d (k+N)
  have he (k) : 0 < e k := hpos _
  have hv (k) : (V : Set (Cn n)) ⊆ smoothingRegion (Ω : Set (Cn n)) (e k) :=
    by intro z hz; exact hN (k+N) (by omega) (subset_closure hz)
  have hf (k) := psh hu.1 hfin hρ (he k)
  have hV : V ≤ Ω := subset_closure.trans hs
  refine ⟨fun k => conv U ρ (e k),⟨fun k => Clip.restrict (hf k).2 V.isOpen (hv k),
    (validRestrict (a := (u,u)) hV ⟨hu,hu⟩).1,fun z hz => ⟨?_,?_⟩⟩,
    fun k => (hf k).1.mono (hv k)⟩
  · intro i j hij
    exact (compare hu.1 hfin hρ (he i) (region_ball (hv i hz))).2 _
      (he j) (hd.antitone (Nat.add_le_add_right hij N))
  have ht : Tendsto e atTop (𝓝[>] 0) := hl.comp (tendsto_add_atTop_nat N)
  have ht' : Tendsto (fun k => (conv U ρ (e k) z : EReal)) atTop (𝓝 (u z : EReal)) :=
    ((regularization hu.1 hfin).2 hρ |>.2.1 z (hV hz)).2.comp ht
  simpa [Function.comp_def] using
    (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp ht'

lemma restrictTest (φ : TestForm Ω) (hs : testSupport φ ⊆ V) :
    ∃ ψ : TestForm V, ∀ z, testAt φ z = testAt ψ z :=
  ⟨fun I J => ⟨φ I J,(φ I J).contDiff,(φ I J).hasCompactSupport,fun _ hz =>
    hs (Set.mem_iUnion.mpr ⟨I,Set.mem_iUnion.mpr ⟨J,hz⟩⟩)⟩,fun _ => rfl⟩

include hn ht hc
lemma diagonal (hw : Expected.continuousWeights) (ha : Valid Ω a) :
    PositiveCurrent n (grad S a a) := by
  have aux (φ : TestForm Ω) :
      grad S a a φ = grad S a a (typePart (n-n) (n-n) φ) ∧
      (StronglyPositiveTest (n-n) φ → (grad S a a φ).im = 0 ∧ 0 ≤ (grad S a a φ).re) := by
    obtain ⟨U,ho,hU,hs,hk⟩ := exists_open_between_and_isCompact_closure
      (compactSupport φ) Ω.isOpen (supportSub φ)
    let V : Opens (Cn n) := ⟨U,ho⟩
    have hv : V ≤ Ω := subset_closure.trans hs
    obtain ⟨R,hR,hr,hcl⟩ := restrictExists hv ht hc
    obtain ⟨ψ,e⟩ := restrictTest (V := V) φ hU
    have H := localGrad hn ht hc hv hr hcl hR ha
    rw [← H ψ φ e,← H _ _ (partAt e (n-n))]
    obtain ⟨f,hf⟩ := regularPath (V := V) hk hs ha.1
    obtain ⟨g,hg⟩ := regularPath (V := V) hk hs ha.2
    let x : Path n := ((f,a.1),(g,a.2))
    have hx : SmoothPath V x := ⟨hf,hg⟩
    have hlim : weakCurrentLimit (fun k => grad R (stage x k) (stage x k)) atTop (grad R a a) := by
      have h := convergence_conditional hw hn hr hcl [] (by simp; omega) (by simp) x x hx hx
      have e0 : product R [] = R := by
        simpa only [RecursiveProduct] using prodSpec hn hr hcl (us := []) (by simp) (by simp)
      simp only [List.map_nil,e0] at h
      exact h
    have hp (k) := smoothPositive hn hr hcl (stageValid hx k) ((hf.2 k).sub (hg.2 k))
    constructor
    · exact tendsto_nhds_unique (hlim ψ) ((hlim _).congr fun k => ((hp k).1.2.2 ψ).symm)
    intro hφ
    have hψ : StronglyPositiveTest (n-n) ψ := by
      refine ⟨fun I J hij => hφ.1 I J ?_,fun z hz => ?_⟩
      · intro h
        exact hij (TestFunction.ext fun z =>
          (congrFun (congrFun (e z) I) J).symm.trans (by unfold testAt; rw [h]; rfl))
      change StronglyPositive _ (testAt ψ z)
      rw [← e]
      exact hφ.2 _ (hv hz)
    exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hlim ψ))
      (tendsto_const_nhds.congr fun k => ((hp k).2 ψ hψ).1.symm),
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hlim ψ))
        (Eventually.of_forall fun k => ((hp k).2 ψ hψ).2)⟩
  exact ⟨⟨le_rfl,le_rfl,fun φ => (aux φ).1⟩,fun φ => (aux φ).2⟩

omit hn ht hc
open private addPsh scalePsh from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure

lemma addPos (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v) {t : ℝ} (ht : 0 < t) :
    BoundedPSH Ω (u + t • v) := by
  constructor
  · simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,EReal.coe_add,EReal.coe_mul]
      using addPsh hu.1 (scalePsh hv.1 ht)
  intro K hk hs
  obtain ⟨C,hC⟩ := hu.2 K hk hs
  obtain ⟨D,hD⟩ := hv.2 K hk hs
  refine ⟨C+t*D,fun z hz => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos ht]
  exact add_le_add (hC z hz) (mul_le_mul_of_nonneg_left (hD z hz) ht.le)

lemma combine (ha : Valid Ω a) (hb : Valid Ω b) (t : ℝ) :
    ∃ c, Valid Ω c ∧ Set.EqOn (val c) ((1 : ℝ) • val a + t • val b) Ω := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · refine ⟨(_, _),⟨addPos ha.1 hb.2 (neg_pos.mpr ht),addPos ha.2 hb.1 (neg_pos.mpr ht)⟩,
      fun z _ => ?_⟩
    simp [val]; ring
  · exact ⟨a,ha,by simp; exact fun _ _ => rfl⟩
  refine ⟨(_, _),⟨addPos ha.1 hb.1 ht,addPos ha.2 hb.2 ht⟩,fun z _ => ?_⟩
  simp [val]; ring

include hn ht hc
lemma quadratic (ha : Valid Ω a) (hb : Valid Ω b) (t : ℝ) :
    ∃ c, Valid Ω c ∧ grad S c c = grad S a a + t • grad S a b +
      t • (grad S a b + t • grad S b b) := by
  obtain ⟨c,hc',he⟩ := combine ha hb t
  have h (d) (hd : Valid Ω d) := linear hn ht hc ha hd hb hc' 1 t he
  refine ⟨c,hc',?_⟩
  rw [h c hc',symmetry S a c,symmetry S b c,h a ha,h b hb,symmetry S b a]
  simp

lemma mixedDegree (hw : Expected.continuousWeights) (ha : Valid Ω a) (hb : Valid Ω b) :
    CurrentDegree n n (grad S a b) := by
  obtain ⟨c,hC,h⟩ := quadratic hn ht hc ha hb 1
  simp only [one_smul] at h
  refine ⟨le_rfl,le_rfl,fun φ => ?_⟩
  have e := (diagonal hn ht hc hw hC).1.2.2 φ
  rw [h] at e
  simp only [add_apply] at e
  rw [(diagonal hn ht hc hw ha).1.2.2 φ,(diagonal hn ht hc hw hb).1.2.2 φ] at e
  linear_combination (norm := ring) e / 2

lemma schwarz (hw : Expected.continuousWeights) (ha : Valid Ω a) (hb : Valid Ω b)
    (φ : TestForm Ω) (hφ : StronglyPositiveTest 0 φ) :
    (grad S a b φ).im = 0 ∧ (grad S a b φ).re ^ 2 ≤
        (grad S a a φ).re * (grad S b b φ).re := by
  have hp (c) (hC : Valid Ω c) := (diagonal hn ht hc hw hC).2 φ
    (by simpa only [Nat.sub_self] using hφ)
  have h (t : ℝ) :
      (grad S a a φ).im + t * (grad S a b φ).im +
        t * ((grad S a b φ).im + t * (grad S b b φ).im) = 0 ∧
      0 ≤ (grad S a a φ).re + t * (grad S a b φ).re +
        t * ((grad S a b φ).re + t * (grad S b b φ).re) := by
    obtain ⟨c,hC,e⟩ := quadratic hn ht hc ha hb t
    have E := hp c hC
    rw [e] at E
    simpa only [add_apply,smul_apply,Complex.add_im,Complex.add_re,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      add_zero,sub_zero] using E
  constructor
  · linarith only [(h 1).1,(hp a ha).1,(hp b hb).1]
  have hd := discrim_le_zero (a := (grad S b b φ).re) (b := 2 * (grad S a b φ).re)
    (c := (grad S a a φ).re) (fun t => by linarith only [(h t).2])
  unfold discrim at hd
  linarith only [hd]

omit hn ht hc
theorem laws_conditional (hw : Expected.continuousWeights) : Laws := by
  intro n hn Ω S ht hc a b ha hb
  refine ⟨formula S a b,mixedDegree hn ht hc hw ha hb,symmetry S a b,
    diagonal hn ht hc hw ha,?_,fun c d hC hD => linear hn ht hc ha hb hC hD,
    locality hn ht hc ha hb,schwarz hn ht hc hw ha hb⟩
  intro hs φ
  refine ⟨_,fun z hz => ?_,smoothGrad hn ht hc ha hs φ⟩
  rw [actAt (energySmooth hs),energyEq hs hz]

end FourVolumes.AN05.Gradient

theorem _root_.«FourVolumes».«AN05».«Gradient».«construction» : _root_.«FourVolumes».«AN05».«Gradient».«Construction» :=
  @_root_.«FourVolumes».«AN05».«Gradient».«construction_conditional»
theorem _root_.«FourVolumes».«AN05».«Gradient».«convergence» : _root_.«FourVolumes».«AN05».«Gradient».«Convergence» :=
  @_root_.«FourVolumes».«AN05».«Gradient».«convergence_conditional» (@_root_.«FourVolumes».«AN05».«BedfordTaylor».«continuousWeights»)
theorem _root_.«FourVolumes».«AN05».«Gradient».«laws» : _root_.«FourVolumes».«AN05».«Gradient».«Laws» :=
  @_root_.«FourVolumes».«AN05».«Gradient».«laws_conditional» (@_root_.«FourVolumes».«AN05».«BedfordTaylor».«continuousWeights»)
