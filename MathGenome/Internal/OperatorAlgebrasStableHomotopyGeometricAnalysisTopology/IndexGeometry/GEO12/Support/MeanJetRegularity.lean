import Mathlib.Analysis.InnerProductSpace.Dual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanJetRegularity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.MeanBounds Set Filter
namespace IndexGeometry.GEO12.MeanJetRegularity
variable {M : Manifold} {m : ℕ}
open private formRep sliceRep rep pt firstRep invSmooth L codim spatial intNE df evalD slice inChart
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
lemma parallelNormal {f : M → Ambient m} (hf : hypersurface f) {x : M}
    {n : Ambient m} (hn : unitNormal f x n) (w : Ambient m)
    (hw : ∀ v, ⟪differential f x v,w⟫_ℝ = 0) : w = ⟪n,w⟫_ℝ • n := by
  let K := (LinearMap.range (L f x))ᗮ
  have memK (u : Ambient m) (hu : ∀ v, ⟪differential f x v,u⟫_ℝ = 0) : u ∈ K := by
    apply (Submodule.mem_orthogonal _ _).mpr
    rintro _ ⟨v,rfl⟩
    exact hu v
  let a : K := ⟨n,memK n hn.2⟩
  have ha : a ≠ 0 := by
    intro h
    have e : n = 0 := congrArg Subtype.val h
    simpa [e] using hn.1
  have hv : (⟨w,memK w hw⟩ : K) ∈ Submodule.span ℝ {a} := by
    rw [(finrank_eq_one_iff_of_nonzero a ha).mp (codim hf x)]
    trivial
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
  have e : w = c • n := congrArg Subtype.val hc.symm
  rw [e,real_inner_smul_right,real_inner_self_eq_norm_sq,hn.1,one_pow,mul_one]

section NormalField
variable {I : Set ℝ} {F : ℝ → M → Ambient m} {t : ℝ}

lemma smoothSpatialDerivative {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {z : E} {u : ℝ × E → G} (ht : t ∈ I)
    (hi : UniqueDiffOn ℝ I)
    (hu : ContDiffWithinAt ℝ ∞ u (I ×ˢ univ) (t,z)) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => fderiv ℝ (fun y => u (q.1,y)) q.2)
      (I ×ˢ univ) (t,z) := by
  let S := I ×ˢ (univ : Set E)
  have hp : (t,z) ∈ S := ⟨ht,trivial⟩
  have h : ContDiffWithinAt ℝ ∞ (fun q =>
      (fderivWithin ℝ u S q).comp (ContinuousLinearMap.inr ℝ ℝ E)) S (t,z) :=
    (hu.fderivWithin_right (hi.prod uniqueDiffOn_univ) (by simp) hp).clm_comp contDiffWithinAt_const
  have hd : ∀ᶠ q in 𝓝[S] (t,z), ContDiffWithinAt ℝ 1 u S q := by
    simpa only [insert_eq_of_mem (show (t,z) ∈ I ×ˢ (univ : Set E) from hp)] using
      (hu.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have he : (fun q : ℝ × E => fderiv ℝ (fun y => u (q.1,y)) q.2) =ᶠ[𝓝[S] (t,z)]
      fun q => (fderivWithin ℝ u S q).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    filter_upwards [hd,self_mem_nhdsWithin] with q hq hq'
    ext v
    exact spatial hq'.1 (hq.differentiableWithinAt one_ne_zero) v
  exact h.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hp)
end NormalField
section Independence
variable {I : Set ℝ} {F : ℝ → M → Ambient m} {t : ℝ} {x : M}
    {N P : ℝ → M → Ambient m}

lemma normal_sign {f : M → Ambient m} (hf : hypersurface f)
    {n p : Ambient m} (hn : unitNormal f x n) (hp : unitNormal f x p) :
    p = n ∨ p = -n := by
  have h := parallelNormal hf hn p hp.2
  have e := congrArg norm h
  rw [hp.1,norm_smul,hn.1,mul_one,Real.norm_eq_abs] at e
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp e.symm with h'|h'
  · left; rwa [h',one_smul] at h
  · right; rwa [h',neg_one_smul] at h

lemma jet_congr (g : RiemannianMetric M) (f : M → Ambient m) {n p : M → Ambient m}
    (k : ℕ) (he : n =ᶠ[𝓝 x] p) : jet g f n k x = jet g f p k x := by
  induction k generalizing x with
  | zero => simp only [jet,he.eq_of_nhds]
  | succ k ih =>
    have he' : ∀ᶠ y in 𝓝 x, jet g f n k y = jet g f p k y :=
      (eventually_eventually_nhds.mpr he).mono fun y hy => ih hy
    funext V
    simp only [jet,MeanBounds.covD,he'.self_of_nhds]
    congr 1
    unfold d
    apply congrArg (fun D : Tangent M x →L[ℝ] TangentSpace 𝓘(ℝ,ℝ) (0 : ℝ) => D (V 0))
    apply EventuallyEq.mfderiv_eq
    filter_upwards [he'] with y hy
    rw [hy]

lemma jet_neg (g : RiemannianMetric M) (f n : M → Ambient m) (k : ℕ) (x : M) :
    jet g f (-n) k x = -jet g f n k x := by
  induction k generalizing x with
  | zero =>
    funext V
    simp only [jet,flowSecondForm,Pi.neg_apply,inner_neg_right]
  | succ k ih =>
    funext V
    simp only [jet,MeanBounds.covD,ih,Pi.neg_apply,Finset.sum_neg_distrib]
    have hd (a : M → ℝ) (u : Tangent M x) : d (fun y => -a y) x u = -d a x u := by
      change mfderiv M.model 𝓘(ℝ,ℝ) (-a) x u = _
      rw [mfderiv_neg]; rfl
    rw [hd]
    ring

lemma pairing_neg (g : RiemannianMetric M) (x : M) (k : ℕ)
    (A B : (Fin k → Tangent M x) → ℝ) :
    MeanBounds.pairing g x k (-A) (-B) = MeanBounds.pairing g x k A B := by
  induction k with
  | zero => simp [MeanBounds.pairing]
  | succ k ih =>
    rw [MeanBounds.pairing,MeanBounds.pairing]
    exact congrArg (traceMetric g x) (funext fun u => funext fun v =>
      ih (fun V => A (Fin.cons u V)) (fun V => B (Fin.cons v V)))

end Independence
section Gauss
variable {f : M → Ambient m} {g : RiemannianMetric M} {x : M}

lemma scalarChartDeriv {a : M → ℝ} {r : Model M → ℝ}
    (he : a =ᶠ[𝓝 x] r ∘ extChartAt M.model x) (hr : DifferentiableAt ℝ r (pt x))
    (u : Tangent M x) :
    d a x u = fderiv ℝ r (pt x) (components x x u) := by
  have he' : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (extChartAt M.model x) x :=
    contMDiffAt_extChartAt
  unfold d
  rw [he.mfderiv_eq, mfderiv_comp (f := extChartAt M.model x) x (mdifferentiableAt_iff_differentiableAt.mpr hr)
    (he'.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl

def acceleration (f : M → Ambient m) (x : M) (u v : Tangent M x) :=
  fderiv ℝ (fderiv ℝ (rep f x)) (pt x) (components x x u) (components x x v)

theorem metricSpatialDerivative
    (hf : ContDiffAt ℝ 2 (rep f x) (pt x))
    (hg : ∀ y u v, g.g y u v = ⟪differential f y u,differential f y v⟫_ℝ)
    (u v w : Tangent M x) :
    d (fun y => g.g y (extend x v y) (extend x w y)) x u =
      ⟪differential f x v,acceleration f x u w⟫_ℝ +
      ⟪acceleration f x u v,differential f x w⟫_ℝ := by
  let J := fun (a : Tangent M x) (z : Model M) => fderiv ℝ (rep f x) z (components x x a)
  have hj (a : Tangent M x) : DifferentiableAt ℝ (J a) (pt x) := df hf _
  let r := fun z => ⟪J v z,J w z⟫_ℝ
  have he : (fun y => g.g y (extend x v y) (extend x w y)) =ᶠ[𝓝 x]
      r ∘ extChartAt M.model x := by
    have hc : ContinuousAt (extChartAt M.model x) x := continuousAt_extChartAt x
    filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x),
      hc.eventually (hf.eventually (by simp))] with y hy hf'
    have h (a : Tangent M x) : differential f y (extend x a y) = J a (extChartAt M.model x y) := by
      rw [firstRep hy (hf'.differentiableAt (by simp))]
      have eq : components x y (extend x a y) = components x x a :=
        ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
      rw [eq]
    rw [hg,h,h]; rfl
  rw [scalarChartDeriv he ((hj v).inner ℝ (hj w)),fderiv_inner_apply ℝ (hj v) (hj w)]
  unfold J acceleration
  rw [evalD hf,evalD hf,firstRep (mem_extChartAt_source x) (hf.differentiableAt (by simp)),
    firstRep (mem_extChartAt_source x) (hf.differentiableAt (by simp))]

theorem gaussAcceleration
    (h : hypersurface f) (hf : ContDiffAt ℝ 2 (rep f x) (pt x))
    (hg : ∀ y u v, g.g y u v = ⟪differential f y u,differential f y v⟫_ℝ)
    {n : Ambient m} (hn : unitNormal f x n) (u v : Tangent M x) :
    acceleration f x u v = differential f x (leviCivita g (extend x v) x u) +
      flowSecondForm f x n u v • n := by
  let Z := acceleration f x u v - differential f x (leviCivita g (extend x v) x u)
  have symm (a b : Tangent M x) : acceleration f x a b = acceleration f x b a :=
    hf.isSymmSndFDerivAt (by simp) _ _
  have hb (i : Fin M.dim) : ⟪differential f x (basis x i),Z⟫_ℝ = 0 := by
    unfold Z
    rw [inner_sub_right,← hg,TensorCalculus.christoffel]
    unfold coordField
    rw [metricSpatialDerivative hf hg,metricSpatialDerivative hf hg,metricSpatialDerivative hf hg,
      symm v u,symm (basis x i) u,symm (basis x i) v]
    rw [real_inner_comm (acceleration f x u v) (differential f x (basis x i)),
      real_inner_comm (acceleration f x u (basis x i)) (differential f x v),
      real_inner_comm (acceleration f x v (basis x i)) (differential f x u)]
    ring
  have hall (w : Tangent M x) : ⟪differential f x w,Z⟫_ℝ = 0 := by
    let a := ((innerₗ (Ambient m)).flip Z).comp (mfderiv M.model 𝓘(ℝ, Ambient m) f x).toLinearMap
    change a w = 0
    have h' : ∀ i, a (basis x i) = 0 := hb
    rw [← (basis x).sum_repr w]
    simp only [map_sum,map_smul,h',smul_zero,Finset.sum_const_zero]
  have hz : ⟪n,Z⟫_ℝ = flowSecondForm f x n u v := by
    unfold Z
    rw [real_inner_comm,inner_sub_left,hn.2,sub_zero,formRep hf]
    rfl
  have he := parallelNormal h hn Z hall
  rw [hz] at he
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp he


end Gauss

section Local
variable {I : Set ℝ} {F N : ℝ → M → Ambient m} {t : ℝ} {x : M}
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
abbrev Reg (I : Set ℝ) (t : ℝ) (x : M) (A : ℝ → M → B) :=
  ContMDiffWithinAt (𝓘(ℝ,ℝ).prod M.model) 𝓘(ℝ,B) ∞ (Function.uncurry A)
    (I ×ˢ univ) (t,x)

def pull (x : M) (A : ℝ → M → B) (q : ℝ × Model M) := A q.1 ((extChartAt M.model x).symm q.2)
def part (x : M) (A : ℝ → M → B) (q : ℝ × Model M) :=
  fderiv ℝ (fun z => pull x A (q.1,z)) q.2
def chartMap (x : M) (q : ℝ × M) := (q.1,extChartAt M.model x q.2)

lemma regPull {A : ℝ → M → B} (hb : M.model.boundary M = ∅) (ha : Reg I t x A) :
    ContDiffWithinAt ℝ ∞ (pull x A) (I ×ˢ univ) (t,pt x) := by
  let e := extChartAt M.model x
  have hc : ContMDiffAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun q : ℝ × Model M => (q.1,e.symm q.2)) (t,pt x) :=
    contMDiffAt_fst.prodMk ((invSmooth hb x).comp (f := Prod.snd) (t,pt x) contMDiffAt_snd)
  have ha' : Reg I t (e.symm (pt x)) A := by
    rw [show e.symm (pt x) = x from e.left_inv (mem_extChartAt_source x)]
    exact ha
  have b := ha'.comp (t,pt x) (hc.contMDiffWithinAt (s := I ×ˢ univ))
    (by intro q h; exact And.intro h.1 (mem_univ _))
  apply contMDiffWithinAt_iff_contDiffWithinAt.mp
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact b

lemma chartSmooth (t : ℝ) (x : M) :
    ContMDiffAt (𝓘(ℝ,ℝ).prod M.model) (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) ∞ (chartMap x) (t,x) :=
  contMDiffAt_fst.prodMk (contMDiffAt_extChartAt.comp (f := Prod.snd) (t,x) contMDiffAt_snd)

lemma regBack {A : ℝ × Model M → B}
    (ha : ContDiffWithinAt ℝ ∞ A (I ×ˢ univ) (t,pt x)) :
    Reg I t x (fun s y => A (s,extChartAt M.model x y)) := by
  have h : ContMDiffWithinAt (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Model M)) 𝓘(ℝ,B) ∞ A (I ×ˢ univ) (t,pt x) := by
    have h := ha.contMDiffWithinAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  exact h.comp (f := chartMap x) (t,x) (chartSmooth t x).contMDiffWithinAt
    (fun _ h => ⟨h.1,trivial⟩)

lemma regComp {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
    {A : ℝ → M → B} (ha : Reg I t x A) {b : B → C} (hb : ContDiff ℝ ∞ b) :
    Reg I t x (fun s y => b (A s y)) :=
  hb.contMDiff.contMDiffAt.comp_contMDiffWithinAt _ ha

lemma chartDiff {A : ℝ → M → B} {s : ℝ} {y : M}
    (hy : y ∈ (extChartAt M.model x).source)
    (ha : DifferentiableAt ℝ (fun z => pull x A (s,z)) (extChartAt M.model x y))
    (v : Tangent M y) :
    mfderiv M.model 𝓘(ℝ,B) (A s) y v = part x A (s,extChartAt M.model x y) (components x y v) := by
  let e := extChartAt M.model x
  have he : A s =ᶠ[𝓝 y] (fun z => pull x A (s,z)) ∘ e := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    exact congrArg (A s) (e.left_inv hz).symm
  have hc : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ e y :=
    contMDiffAt_extChartAt' (by simpa [e] using hy)
  rw [he.mfderiv_eq,mfderiv_comp _ (mdifferentiableAt_iff_differentiableAt.mpr ha)
    (hc.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  rfl

def aug (J : Model M →L[ℝ] Ambient m) (n : Ambient m) :
    Model M × ℝ →L[ℝ] Ambient m :=
  J.comp (.fst ℝ _ _) + (ContinuousLinearMap.snd ℝ (Model M) ℝ).smulRight n

lemma aug_apply (J : Model M →L[ℝ] Ambient m) (n : Ambient m) (z : Model M × ℝ) :
    aug (M := M) J n z = J z.1 + z.2 • n := rfl

lemma augInv {f : M → Ambient m} (hf : hypersurface f) {n : Ambient m}
    (hn : unitNormal f x n) (J : Model M →L[ℝ] Ambient m)
    (hj : ∀ v, differential f x v = J (components x x v)) :
    (aug (M := M) J n).IsInvertible := by
  let A := (aug (M := M) J n).toLinearMap
  have hi : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨z,r⟩ h
    change J z + r • n = 0 at h
    let v := (mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model x) x).inverse z
    have hv : components x x v = z :=
      ((isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)).inverse_apply_eq.mp
        (show v = v from rfl)).symm
    rw [← hv, ← hj] at h
    have hr := congrArg (fun w => ⟪w,n⟫_ℝ) h
    simp only [inner_add_left,hn.2,real_inner_smul_left,real_inner_self_eq_norm_sq,hn.1,
      one_pow,mul_one,zero_add,inner_zero_left] at hr
    subst r
    rw [zero_smul,add_zero] at h
    have hz : v = 0 := hf.2.2.2 x (h.trans (map_zero (mfderiv M.model 𝓘(ℝ,Ambient m) f x)).symm)
    rw [← hv,hz]
    exact Prod.ext (map_zero (mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model x) x)) rfl
  have hd : Module.finrank ℝ (Model M × ℝ) = Module.finrank ℝ (Ambient m) := by
    simp [Ambient,Model,Module.finrank_prod,hf.1]
  have hbij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd (f := A)).mp hi
  exact ⟨(LinearEquiv.ofBijective A ⟨hi,hbij⟩).toContinuousLinearEquiv,rfl⟩

lemma nearDiff {A : ℝ → M → B} (ht : t ∈ I)
    (ha : ContDiffWithinAt ℝ ∞ (pull x A) (I ×ˢ univ) (t,pt x)) :
    ∀ᶠ q in 𝓝[I ×ˢ univ] (t,x), DifferentiableAt ℝ (fun z => pull x A (q.1,z))
      (extChartAt M.model x q.2) := by
  have hc : Tendsto (chartMap x) (𝓝[I ×ˢ univ] (t,x)) (𝓝[I ×ˢ univ] (t,pt x)) :=
    (chartSmooth t x).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => ⟨h.1,trivial⟩)
  have hd : ∀ᶠ q in 𝓝[I ×ˢ univ] (t,pt x), ContDiffWithinAt ℝ 1 (pull x A) (I ×ˢ univ) q := by
    simpa only [insert_eq_of_mem (show (t,pt x) ∈ I ×ˢ (univ : Set (Model M)) from ⟨ht,trivial⟩)]
      using (ha.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  filter_upwards [hc.eventually hd,self_mem_nhdsWithin] with q hq h
  exact (slice h.1 hq).differentiableAt one_ne_zero

lemma ambientDerivative {A : ℝ → M → B} (hf : smoothMCF I F) (ht : t ∈ I)
    (hn : LocalNormal F I t x N) (ha : Reg I t x A) :
    ∃ D : ℝ → M → Ambient m →L[ℝ] B, Reg I t x D ∧
      ∀ᶠ q in 𝓝[I ×ˢ univ] (t,x), MDifferentiableAt M.model 𝓘(ℝ,B) (A q.1) q.2 ∧
        D q.1 q.2 (N q.1 q.2) = 0 ∧ ∀ v : Tangent M q.2, D q.1 q.2 (differential (F q.1) q.2 v) =
          mfderiv M.model 𝓘(ℝ,B) (A q.1) q.2 v := by
  let e := extChartAt M.model x
  let H := fun q => aug (M := M) (part x F q) (pull x N q)
  let K := fun q => (ContinuousLinearMap.fst ℝ (Model M) ℝ).comp (H q).inverse
  let S := I ×ˢ (univ : Set (Model M))
  have hs := (hf.2.2.2 t ht).1
  have hF := regPull (A := F) hs.2.1 (hf.2.2.1 (t,x) ⟨ht,trivial⟩)
  have hN := regPull (A := N) hs.2.1 hn.1
  have hA := regPull hs.2.1 ha
  have hu := uniqueDiffOn_convex hf.1.convex (intNE hf.1 hf.2.1)
  have hj : ContDiffWithinAt ℝ ∞ (part x F) S (t,pt x) := smoothSpatialDerivative ht hu hF
  have hh : ContDiffWithinAt ℝ ∞ H S (t,pt x) := by
    exact (hj.clm_comp contDiffWithinAt_const).add
      (((ContinuousLinearMap.smulRightL ℝ (Model M × ℝ) (Ambient m))
        (ContinuousLinearMap.snd ℝ _ _)).contDiff.comp_contDiffWithinAt hN)
  have he : e.symm (pt x) = x := e.left_inv (mem_extChartAt_source x)
  have hi : (H (t,pt x)).IsInvertible := by
    have hnorm : unitNormal (F t) x (N t x) := hn.2.self_of_nhdsWithin ⟨ht,trivial⟩
    apply augInv hs (x := x) (n := pull x N (t,pt x)) (by change unitNormal _ _ (N t (e.symm (pt x))); rwa [he])
    exact chartDiff (mem_extChartAt_source x) ((slice ht hF).differentiableAt (by simp))
  have hk : ContDiffWithinAt ℝ ∞ K S (t,pt x) :=
    contDiffWithinAt_const.clm_comp (hi.contDiffAt_map_inverse.comp_contDiffWithinAt _ hh)
  refine ⟨fun s y => (part x A (s,e y)).comp (K (s,e y)),
    regBack ((smoothSpatialDerivative ht hu hA).clm_comp hk),?_⟩
  have hc : Tendsto (chartMap x) (𝓝[I ×ˢ univ] (t,x)) (𝓝[S] (t,pt x)) :=
    (chartSmooth t x).continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => ⟨h.1,trivial⟩)
  have hsrc : ∀ᶠ q in 𝓝[I ×ˢ univ] (t,x), q.2 ∈ e.source :=
    continuousAt_snd.continuousWithinAt.eventually
      ((isOpen_extChartAt_source (I := M.model) x).eventually_mem (mem_extChartAt_source x))
  filter_upwards [hsrc,nearDiff ht hF,nearDiff ht hA,
    hc.eventually (hh.continuousWithinAt.eventually hi.eventually_nhds)] with ⟨s,y⟩ hy h1 h2 h3
  change (H (s,e y)).IsInvertible at h3
  have inv (z : Model M × ℝ) : K (s,e y) (H (s,e y) z) = z.1 := by
    unfold K
    rw [ContinuousLinearMap.comp_apply,h3.inverse_apply_eq.mpr rfl]
    rfl
  refine ⟨?_,?_,fun v => ?_⟩
  · have hc' : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ e y :=
      contMDiffAt_extChartAt' (by simpa [e] using hy)
    apply ((mdifferentiableAt_iff_differentiableAt.mpr h2).comp y
      (hc'.mdifferentiableAt (by simp))).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    exact congrArg (A s) (e.left_inv hz).symm
  · have h0 : H (s,e y) (0,1) = N s y := by
      simp only [H,aug_apply,pull,map_zero,one_smul,zero_add,show (extChartAt M.model x).symm (e y) = y from e.left_inv hy]
    change part x A (s,e y) (K (s,e y) (N s y)) = 0
    rw [← h0,inv]; exact map_zero _
  · have h0 : H (s,e y) (components x y v,0) = differential (F s) y v := by
      refine Eq.trans ?_ (firstRep (f := F s) (y := y) hy h1 v).symm
      simp only [H,aug_apply,zero_smul,add_zero]; rfl
    change part x A (s,e y) (K (s,e y) (differential (F s) y v)) = _
    rw [← h0,inv]
    exact (chartDiff hy h2 v).symm

end Local
section Spatial
variable {x : M} {f n : M → Ambient m} {g : RiemannianMetric M}

lemma pushDiff (hf : ContDiffAt ℝ 2 (rep f x) (pt x)) (v : Tangent M x) :
    MDifferentiableAt M.model 𝓘(ℝ,Ambient m) (fun y => differential f y (extend x v y)) x ∧
    ∀ u, differential (fun y => differential f y (extend x v y)) x u = acceleration f x u v := by
  let J := fun z => fderiv ℝ (rep f x) z (components x x v)
  have hj : DifferentiableAt ℝ J (pt x) := df hf _
  have he : (fun y => differential f y (extend x v y)) =ᶠ[𝓝 x] J ∘ extChartAt M.model x := by
    have hc : ContinuousAt (extChartAt M.model x) x := continuousAt_extChartAt x
    filter_upwards [(isOpen_extChartAt_source (I := M.model) x).mem_nhds (mem_extChartAt_source x),
      hc.eventually (hf.eventually (by simp))] with y hy hf'
    rw [firstRep hy (hf'.differentiableAt (by simp))]
    have eq : components x y (extend x v y) = components x x v :=
      ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm
    rw [eq]; rfl
  refine ⟨?_,fun u => ?_⟩
  · exact ((mdifferentiableAt_iff_differentiableAt.mpr hj).comp (f := extChartAt M.model x) x
      (contMDiffAt_extChartAt (n := ∞) |>.mdifferentiableAt (by simp))).congr_of_eventuallyEq he
  · rw [inChart (mem_extChartAt_source x) he hj]
    unfold J
    rw [evalD hf]; rfl

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
def localRep (x : M) (a : M → B) := a ∘ (extChartAt M.model x).symm

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
lemma repVal (x : M) (a : M → B) : localRep x a (pt x) = a x :=
  congrArg a ((extChartAt M.model x).left_inv (mem_extChartAt_source x))

lemma repDiff (hb : M.model.boundary M = ∅) {a : M → B}
    (ha : MDifferentiableAt M.model 𝓘(ℝ,B) a x) :
    DifferentiableAt ℝ (localRep x a) (pt x) := by
  have h : MDifferentiableAt M.model 𝓘(ℝ,B) a ((extChartAt M.model x).symm (pt x)) := by
    rw [show (extChartAt M.model x).symm (pt x) = x from
      (extChartAt M.model x).left_inv (mem_extChartAt_source x)]
    exact ha
  exact mdifferentiableAt_iff_differentiableAt.mp
    (h.comp _ ((invSmooth hb x).mdifferentiableAt (by simp)))

lemma repDeriv {a : M → B} (ha : DifferentiableAt ℝ (localRep x a) (pt x))
    (u : Tangent M x) :
    fderiv ℝ (localRep x a) (pt x) (components x x u) = mfderiv M.model 𝓘(ℝ,B) a x u :=
  (chartDiff (A := fun _ => a) (s := 0) (mem_extChartAt_source x) ha u).symm

lemma formNormal (h : hypersurface f) (hf : ContDiffAt ℝ 2 (rep f x) (pt x))
    (hn : ∀ᶠ y in 𝓝 x, unitNormal f y (n y))
    (hd : MDifferentiableAt M.model 𝓘(ℝ,Ambient m) n x) (u v : Tangent M x) :
    -⟪differential n x u,differential f x v⟫_ℝ = flowSecondForm f x (n x) u v := by
  let b := fun y => differential f y (extend x v y)
  have hb := repDiff h.2.1 (pushDiff hf v).1
  have ha := repDiff h.2.1 hd
  have he : (fun z => ⟪localRep x n z,localRep x b z⟫_ℝ) =ᶠ[𝓝 (pt x)] fun _ => 0 := by
    have hc := (invSmooth h.2.1 x).continuousAt
    have h0 : (extChartAt M.model x).symm (pt x) = x :=
      (extChartAt M.model x).left_inv (mem_extChartAt_source x)
    have hp : Tendsto (extChartAt M.model x).symm (𝓝 (pt x)) (𝓝 x) := by
      unfold ContinuousAt at hc
      change Tendsto _ _ (𝓝 ((extChartAt M.model x).symm (pt x))) at hc
      rwa [h0] at hc
    filter_upwards [hp.eventually hn] with z hz
    rw [real_inner_comm]; exact hz.2 _
  have hz := congrArg (fun D : Model M →L[ℝ] ℝ => D (components x x u)) (he.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_inner_apply ℝ ha hb,repVal,repVal,repDeriv ha,repDeriv hb,
    (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (pt x)).fderiv,zero_apply] at hz
  change ⟪n x,differential b x u⟫_ℝ + ⟪differential n x u,differential f x (extend x v x)⟫_ℝ = 0 at hz
  rw [Transport.Native.extend_self,real_inner_comm (differential b x u)] at hz
  exact (eq_neg_of_add_eq_zero_left hz).symm

abbrev Arr (m k : ℕ) := Ambient m [×k]→L[ℝ] ℝ

lemma derivEval {k : ℕ} (hb : M.model.boundary M = ∅) {A : M → Arr m k}
    (ha : MDifferentiableAt M.model 𝓘(ℝ,Arr m k) A x)
    (b : Fin k → M → Ambient m) (hb' : ∀ i, MDifferentiableAt M.model 𝓘(ℝ,Ambient m) (b i) x)
    (u : Tangent M x) :
    d (fun y => A y (fun i => b i y)) x u =
      (show Arr m k from mfderiv M.model 𝓘(ℝ,Arr m k) A x u) (fun i => b i x) +
      ∑ i, A x (Function.update (fun i => b i x) i (differential (b i) x u)) := by
  have hA := repDiff hb ha
  have hB := fun i => repDiff hb (hb' i)
  have hd := hA.hasFDerivAt.continuousMultilinearMap_apply
    (g := fun i => localRep x (b i)) (fun i => (hB i).hasFDerivAt)
  unfold d
  rw [← repDeriv (a := fun y => A y (fun i => b i y)) hd.differentiableAt]
  change fderiv ℝ (fun z => localRep x A z (fun i => localRep x (b i) z)) _ _ = _
  rw [hd.fderiv]
  simp only [add_apply,sum_apply,
    ContinuousLinearMap.comp_apply,
    repVal,repDeriv hA,repDeriv (hB _)]
  rfl

def ip : Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ := innerSL ℝ
def proj (n : Ambient m) : Ambient m →L[ℝ] Ambient m :=
  .id ℝ _ - (ip n).smulRight n

lemma proj_apply (n w : Ambient m) : proj n w = w - ⟪n,w⟫_ℝ • n := rfl

lemma proj_push {n : Ambient m} (hn : unitNormal f x n) (v : Tangent M x) :
    proj n (differential f x v) = differential f x v := by
  rw [proj_apply,real_inner_comm,hn.2,zero_smul,sub_zero]

lemma proj_self {n : Ambient m} (hn : ‖n‖ = 1) : proj n n = 0 := by
  rw [proj_apply,real_inner_self_eq_norm_sq,hn,one_pow,one_smul,sub_self]

def restrictArr {k : ℕ} (n : Ambient m) (A : Arr m k) : Arr m k :=
  A.compContinuousLinearMap fun _ => proj n

def Tangential {k : ℕ} (n : Ambient m) (A : Arr m k) :=
  ∀ V, A (fun i => proj n (V i)) = A V

lemma tangential {k : ℕ} {n : Ambient m} (hn : ‖n‖ = 1) (A : Arr m k) :
    Tangential n (restrictArr n A) := by
  intro V
  change A (fun i => proj n (proj n (V i))) = A (fun i => proj n (V i))
  congr 1
  funext i
  rw [proj_apply n (V i)]
  rw [map_sub,map_smul,proj_self hn,smul_zero,sub_zero]; rfl

lemma smoothRestrict (k : ℕ) :
    ContDiff ℝ ∞ (fun z : Ambient m × Arr m k => restrictArr z.1 z.2) := by
  have hp : ContDiff ℝ ∞ (proj (m := m)) :=
    contDiff_const.sub (((ContinuousLinearMap.smulRightL ℝ (Ambient m) (Ambient m)).contDiff.comp
      ip.contDiff).clm_apply contDiff_id)
  let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin k => Ambient m) (fun _ => Ambient m) ℝ
  have h : ContDiff ℝ ∞ (fun z : Ambient m × Arr m k => fun _ : Fin k => proj z.1) :=
    contDiff_pi.mpr fun _ => hp.comp contDiff_fst
  exact (C.contDiff.comp h).clm_apply contDiff_snd

def baseArr (D : Ambient m →L[ℝ] Ambient m) : Arr m 2 :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Ambient m) ℝ).symm
    ((continuousMultilinearCurryFin1 ℝ (Ambient m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((-ip).comp D))

lemma base_apply (D : Ambient m →L[ℝ] Ambient m) (V : Fin 2 → Ambient m) :
    baseArr D V = -⟪D (V 0),V 1⟫_ℝ := rfl


def nextArr {k : ℕ} (D : Ambient m →L[ℝ] Arr m k) : Arr m (k+1) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Ambient m) ℝ).symm D

lemma smoothNext (k : ℕ) : ContDiff ℝ ∞ (nextArr (m := m) (k := k)) := by
  let L : (Ambient m →L[ℝ] Arr m k) →L[ℝ] Arr m (k+1) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Ambient m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Ambient m →L[ℝ] Arr m k) (F := Arr m (k+1)) L

lemma smoothBase : ContDiff ℝ ∞ (baseArr (m := m)) := by
  let L := (continuousMultilinearCurryFin1 ℝ (Ambient m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : ContDiff ℝ ∞ (fun D : Ambient m →L[ℝ] Ambient m => L.comp ((-ip).comp D)) :=
    contDiff_const.clm_comp (contDiff_const.clm_comp contDiff_id)
  exact (smoothNext 1).comp h

lemma covRep {k : ℕ} {A : M → Arr m k} {a : Form M k}
    (h : hypersurface f) (hf : ContDiffAt ℝ 2 (rep f x) (pt x))
    (hg : ∀ y u v, g.g y u v = ⟪differential f y u,differential f y v⟫_ℝ)
    {n : Ambient m} (hn : unitNormal f x n)
    (ha : MDifferentiableAt M.model 𝓘(ℝ,Arr m k) A x)
    (htan : Tangential n (A x))
    (he : ∀ᶠ y in 𝓝 x, ∀ V, a y V = A y (fun i => differential f y (V i)))
    (D : Ambient m →L[ℝ] Arr m k)
    (hd : ∀ v, D (differential f x v) = mfderiv M.model 𝓘(ℝ,Arr m k) A x v)
    (V : Fin (k+1) → Tangent M x) :
    MeanBounds.covD g a x V =
      restrictArr n (nextArr D) (fun i => differential f x (V i)) := by
  let W : Fin k → Tangent M x := Fin.tail V
  let b := fun i y => differential f y (extend x (W i) y)
  have he' : (fun y => a y (fun i => extend x (W i) y)) =ᶠ[𝓝 x]
      (fun y => A y (fun i => b i y)) := he.mono fun y hy => hy _
  have hd' := derivEval h.2.1 ha b (fun i => (pushDiff hf (W i)).1) (V 0)
  have hc (i : Fin k) :
      A x (Function.update (fun j => b j x) i (differential (b i) x (V 0))) =
      a x (Function.update W i (leviCivita g (extend x (W i)) x (V 0))) := by
    rw [he.self_of_nhds,← htan]
    congr 1
    funext j
    by_cases hij : j = i
    · subst j
      simp only [Function.update_self]
      rw [(pushDiff hf (W i)).2,gaussAcceleration h hf hg hn,map_add,proj_push hn,
        map_smul,proj_self hn.1,smul_zero,add_zero]
    · simp only [Function.update_of_ne hij,b,Transport.Native.extend_self,proj_push hn]
  change d (fun y => a y (fun i => extend x (W i) y)) x (V 0) -
      (∑ i, a x (Function.update W i (leviCivita g (extend x (W i)) x (V 0)))) =
    D (proj n (differential f x (V 0))) (fun i => proj n (differential f x (W i)))
  rw [TensorCalculus.d_congr he',hd']
  simp only [hc,add_sub_cancel_right]
  simp only [proj_push hn,hd,b,Transport.Native.extend_self]

end Spatial

section Induction
variable {I : Set ℝ} {F N : ℝ → M → Ambient m} {t : ℝ} {x : M}
    {g : ℝ → RiemannianMetric M}

lemma nearSlice {p : ℝ × M → Prop} (h : ∀ᶠ q in 𝓝[I ×ˢ univ] (t,x), p q) :
    ∀ᶠ q in 𝓝[I ×ˢ univ] (t,x), ∀ᶠ y in 𝓝 q.2, p (q.1,y) := by
  filter_upwards [eventually_eventually_nhdsWithin.mpr h,self_mem_nhdsWithin] with q hq hmem
  have hs : Tendsto (fun y => (q.1,y)) (𝓝 q.2) (𝓝[I ×ˢ univ] q) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨hmem.1,trivial⟩⟩
  exact hs.eventually hq

lemma regRestrict {k : ℕ} {A : ℝ → M → Arr m k} (hn : Reg I t x N) (ha : Reg I t x A) :
    Reg I t x (fun s y => restrictArr (N s y) (A s y)) :=
  regComp (A := fun s y => (N s y,A s y)) (hn.prodMk_space ha) (smoothRestrict k)

theorem jetRep (hf : smoothMCF I F) (ht : t ∈ I) (hg : Induced F I g)
    (hn : LocalNormal F I t x N) (k : ℕ) :
    ∃ A : ℝ → M → Arr m (2+k), Reg I t x A ∧
      ∀ᶠ q in 𝓝[I ×ˢ univ] (t,x), Tangential (N q.1 q.2) (A q.1 q.2) ∧
        ∀ V, jet (g q.1) (F q.1) (N q.1) k q.2 V =
          A q.1 q.2 (fun i => differential (F q.1) q.2 (V i)) := by
  induction k with
  | zero =>
    obtain ⟨D,hd,he⟩ := ambientDerivative hf ht hn (A := N) hn.1
    refine ⟨fun s y => restrictArr (N s y) (baseArr (D s y)),
      regRestrict hn.1 (regComp hd smoothBase),?_⟩
    filter_upwards [he,nearSlice hn.2,hn.2,self_mem_nhdsWithin] with q hq hnear hnorm hmem
    refine ⟨tangential hnorm.1 _,fun V => ?_⟩
    change flowSecondForm (F q.1) q.2 (N q.1 q.2) (V 0) (V 1) =
      -⟪D q.1 q.2 (proj (N q.1 q.2) (differential (F q.1) q.2 (V 0))),
        proj (N q.1 q.2) (differential (F q.1) q.2 (V 1))⟫_ℝ
    rw [proj_push hnorm,proj_push hnorm,hq.2.2 (V 0)]
    exact (formNormal (hf.2.2.2 q.1 hmem.1).1 (sliceRep hf hmem.1 q.2) hnear hq.1 _ _).symm
  | succ k ih =>
    obtain ⟨A,ha,he⟩ := ih
    obtain ⟨D,hd,hd'⟩ := ambientDerivative hf ht hn ha
    refine ⟨fun s y => restrictArr (N s y) (nextArr (D s y)),
      regRestrict hn.1 (regComp hd (smoothNext _)),?_⟩
    filter_upwards [he,nearSlice he,hd',hn.2,self_mem_nhdsWithin] with q hq hnear hD hnorm hmem
    refine ⟨tangential hnorm.1 _,fun V => ?_⟩
    rw [jet]
    exact covRep (hf.2.2.2 q.1 hmem.1).1 (sliceRep hf hmem.1 q.2) (hg q.1 hmem.1)
      hnorm hD.1 hq.1 (hnear.mono fun y hy => hy.2) _ hD.2.2 V

theorem jetMultilinear : Specs.IndexGeometry.GEO12.MeanJetRegularity.jetMultilinear := by
  intro M m T F g hf _ hg t ht x N hn k
  obtain ⟨A,_,he⟩ := jetRep hf.2 ht hg hn k
  exact ⟨(A t x).toMultilinearMap.compLinearMap (fun _ => L (F t) x),
    fun V => ((he.self_of_nhdsWithin ⟨ht,trivial⟩).2 V).symm⟩

end Induction

section Pairing
variable {x : M} {f : M → Ambient m} {n : Ambient m} {g : RiemannianMetric M}

abbrev orth (m : ℕ) := EuclideanSpace.basisFun (Fin (m+1)) ℝ

lemma traceRank (h : hypersurface f)
    (hg : ∀ u v, g.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (hn : unitNormal f x n) (a b : Ambient m →L[ℝ] ℝ) (ha : a n = 0) :
    traceMetric g x (fun u v => a (differential f x u) * b (differential f x v)) =
      ∑ i, a (orth m i) * b (orth m i) := by
  let c := b.toLinearMap.comp (L f x)
  let v := sharp g x c
  let w := (InnerProductSpace.toDual ℝ (Ambient m)).symm b
  have hw (z : Ambient m) : ⟪w,z⟫_ℝ = b z := InnerProductSpace.toDual_symm_apply
  have hd (u : Tangent M x) : ⟪differential f x u,w - differential f x v⟫_ℝ = 0 := by
    rw [inner_sub_right,real_inner_comm w,hw,← hg,TensorCalculus.metricDual]
    exact sub_self _
  have he := congrArg a (parallelNormal h hn _ hd)
  rw [map_sub,map_smul,ha,smul_zero,sub_eq_zero] at he
  calc
    _ = a (L f x v) := by
      unfold v sharp traceMetric
      simp only [map_sum,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change _ = ((gram g x (basis x))⁻¹ i j * b (differential f x (basis x j))) *
        a (differential f x (basis x i))
      ring
    _ = a w := he.symm
    _ = _ := by
      conv_lhs => rw [← (orth m).sum_repr w]
      simp only [map_sum,map_smul,smul_eq_mul,OrthonormalBasis.repr_apply_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm w,hw,mul_comm]

lemma traceSum {ι : Type} [Fintype ι] (B : ι → Tangent M x → Tangent M x → ℝ) :
    traceMetric g x (fun u v => ∑ i, B i u v) = ∑ i, traceMetric g x (B i) := by
  unfold traceMetric
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

def firstSlot {k : ℕ} (A : Arr m (k+1)) (V : Fin k → Ambient m) : Ambient m →L[ℝ] ℝ :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Ambient m) ℝ V).comp A.curryLeft

lemma projCons {k : ℕ} {A : Arr m (k+1)} (ha : Tangential n A)
    (u : Ambient m) (V : Fin k → Ambient m) :
    A (Fin.cons (proj n u) (proj n ∘ V)) = A (Fin.cons u V) := by
  rw [← Fin.comp_cons]
  exact ha _

lemma pairRep (h : hypersurface f)
    (hg : ∀ u v, g.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (hn : unitNormal f x n) (k : ℕ) (A B : Arr m k) (ha : Tangential n A)
    (hb : Tangential n B) :
    MeanBounds.pairing g x k (fun V => A (differential f x ∘ V))
        (fun V => B (differential f x ∘ V)) =
      ∑ V : Fin k → Fin (m+1), A (orth m ∘ V) * B (orth m ∘ V) := by
  induction k with
  | zero =>
    rw [MeanBounds.pairing,Fintype.sum_unique]
    exact congrArg₂ (fun u v => A u * B v) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | succ k ih =>
    let C := fun (V : Fin k → Fin (m+1)) (u v : Tangent M x) =>
      firstSlot A (orth m ∘ V) (differential f x u) *
      firstSlot B (orth m ∘ V) (differential f x v)
    rw [MeanBounds.pairing]
    trans traceMetric g x (fun u v => ∑ V, C V u v)
    · apply congrArg (traceMetric g x)
      funext u v
      simp only [Fin.comp_cons]
      apply ih (A.curryLeft (differential f x u)) (B.curryLeft (differential f x v))
      · intro W
        simpa only [proj_push hn, ContinuousMultilinearMap.curryLeft_apply, Function.comp_def] using projCons ha (differential f x u) W
      · intro W
        simpa only [proj_push hn, ContinuousMultilinearMap.curryLeft_apply, Function.comp_def] using projCons hb (differential f x v) W
    · rw [traceSum C,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin (m+1))),
        Fintype.sum_prod_type,Finset.sum_comm (s := Finset.univ (α := Fin (m+1)))]
      refine Finset.sum_congr rfl fun V _ => ?_
      have hz : firstSlot A (orth m ∘ V) n = 0 := by
        change A (Fin.cons n (orth m ∘ V)) = 0
        rw [← projCons ha,proj_self hn.1]
        exact map_zero (firstSlot A _)
      refine (traceRank h hg hn (firstSlot A (orth m ∘ V)) (firstSlot B (orth m ∘ V)) hz).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = A (orth m ∘ Fin.cons i V) * B (orth m ∘ Fin.cons i V)
      rw [Fin.comp_cons]
      rfl

def square {k : ℕ} (A : Arr m k) :=
  ∑ V : Fin k → Fin (m+1), A (orth m ∘ V) * A (orth m ∘ V)

lemma smoothSquare (k : ℕ) : ContDiff ℝ ∞ (square (m := m) (k := k)) := by
  unfold square
  apply ContDiff.sum
  intro V _
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Ambient m) ℝ (orth m ∘ V)
  exact E.contDiff.mul E.contDiff

end Pairing

section Energy
variable {I : Set ℝ} {F N P : ℝ → M → Ambient m} {t : ℝ} {x : M}
    {g : ℝ → RiemannianMetric M}

-- Only continuity on the slice at this point is needed for the reference normal.
lemma germSign (hf : smoothMCF I F) (ht : t ∈ I)
    (hx : ∀ᶠ y in 𝓝 x, unitNormal (F t) y (N t y)) (hN : ContinuousAt (N t) x)
    (hp : LocalNormal F I t x P) :
    P t =ᶠ[𝓝 x] N t ∨ P t =ᶠ[𝓝 x] -N t := by
  have htx : Tendsto (fun y => (t,y)) (𝓝 x) (𝓝[I ×ˢ univ] (t,x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.prodMk continuous_id).continuousAt,
      Eventually.of_forall fun _ => ⟨ht,trivial⟩⟩
  have hP : ContinuousAt (P t) x :=
    (show Tendsto (Function.uncurry P) _ _ from hp.1.continuousWithinAt).comp htx
  have he : ∀ᶠ y in 𝓝 x, P t y = N t y ∨ P t y = -N t y := by
    filter_upwards [hx,htx.eventually hp.2] with y hy hy'
    exact normal_sign (hf.2.2.2 t ht).1 hy hy'
  by_cases e : P t x = N t x
  · left
    have hne : P t x ≠ (-N t) x := by
      rw [e,Pi.neg_apply]
      intro h
      have hnorm : ‖N t x‖ = 1 := hx.self_of_nhds.1
      have hc := congrArg (fun v => ⟪N t x,v⟫_ℝ) h
      simp only [inner_neg_right,real_inner_self_eq_norm_sq,hnorm] at hc
      norm_num at hc
    filter_upwards [he,(hP.sub hN.neg).eventually_ne (sub_ne_zero.mpr hne)] with y hy hne'
    exact hy.resolve_right (sub_ne_zero.mp hne')
  · right
    filter_upwards [he,(hP.sub hN).eventually_ne (sub_ne_zero.mpr e)] with y hy hne
    exact hy.resolve_left (sub_ne_zero.mp hne)

lemma energyReg (hf : smoothMCF I F) (ht : t ∈ I) (hg : Induced F I g)
    (y : ℕ → ℝ → M → ℝ)
    (hy : ∀ s ∈ I, ∀ z, (∃ N, LocalNormal F I s z N) ∧
      ∀ N, LocalNormal F I s z N → ∀ k, y k s z = energy (g s) (F s) (N s) k z)
    (k : ℕ) (x : M) : Reg I t x (y k) := by
  obtain ⟨N,hn⟩ := (hy t ht x).1
  obtain ⟨A,ha,he⟩ := jetRep hf ht hg hn k
  obtain ⟨_,_,hd⟩ := ambientDerivative hf ht hn (A := N) hn.1
  apply (regComp ha (smoothSquare _)).congr_of_eventuallyEq_of_mem _ ⟨ht,trivial⟩
  filter_upwards [he,hd,nearSlice hn.2,hn.2,self_mem_nhdsWithin] with q hq hD hnear hnorm hmem
  obtain ⟨P,hp⟩ := (hy q.1 hmem.1 q.2).1
  change y k q.1 q.2 = square (A q.1 q.2)
  rw [(hy q.1 hmem.1 q.2).2 P hp]
  trans energy (g q.1) (F q.1) (N q.1) k q.2
  · unfold energy
    rcases germSign hf hmem.1 (N := N) hnear hD.1.continuousAt hp with h|h
    · rw [jet_congr _ _ k h]
    · rw [jet_congr _ _ k h,jet_neg,pairing_neg]
  · unfold energy
    rw [funext hq.2]
    exact pairRep (hf.2.2.2 q.1 hmem.1).1 (hg q.1 hmem.1 q.2) hnorm _ _ _ hq.1 hq.1

theorem regularity : Specs.IndexGeometry.GEO12.MeanJetRegularity.regularity := by
  intro M m T F g y hf _ hg hy
  constructor
  · intro k q hq
    exact (energyReg hf.2 hq.1 hg y hy k q.2).continuousWithinAt
  · intro k t ht x _
    have ht' : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
    have hs : ContMDiffWithinAt M.model (𝓘(ℝ,ℝ).prod M.model) ∞ (fun z : M => (t,z)) univ x :=
      contMDiffWithinAt_const.prodMk contMDiffWithinAt_id
    exact (energyReg hf.2 ht' hg y hy k x).comp (f := fun z : M => (t,z)) x hs
      (fun _ _ => ⟨ht',trivial⟩)

end Energy
end IndexGeometry.GEO12.MeanJetRegularity
