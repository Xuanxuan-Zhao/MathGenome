import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_MONOTONE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RecursiveProduct
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ClipPotentials

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.WeightedConvergence
noncomputable section
open TopologicalSpace Filter Finset
open scoped ContDiff Topology
namespace FourVolumes.AN05.BedfordTaylor
open Recursive FormCalculus FormCalculus.localRep StrongCone Regularization
variable {n p : ℕ} {Ω V : Opens (Cn n)} {T S R Q : Current Ω} {u v : Cn n → ℝ}

theorem decreasingContinuity_conditional :
    Expected.weightedConvergence → Expected.decreasingContinuity := fun h => h

private lemma exchange (a c : Form n) (ha : HasBidegree 1 1 a) (i j : Fin n) :
    w a (w (formWedge (dz i) (dzBar j)) c) = w (formWedge (dz i) (dzBar j)) (w a c) := by
  have pair (d : Form n) : w (formWedge (dz i) (dzBar j)) d =
      leftWedge (dz i) (leftWedge (dzBar j) d) := by
    have hb : w (dzBar j) d = leftWedge (dzBar j) d := rfl
    exact (W_z1 (LinearMap.mul ℂ ℂ) (dzBar j) d i).trans (by rw [← hb]; rfl)
  rw [pair,pair]
  have hz := W_z2 (LinearMap.mul ℂ ℂ) a (leftWedge (dzBar j) c) i ha
  have hb := W_b2 (LinearMap.mul ℂ ℂ) a c j ha
  norm_num at hz hb
  exact hz.trans (congrArg (leftWedge (dz i)) hb)

private lemma commute (hu : ContDiffOn ℝ ∞ u Ω) (hv : ContDiffOn ℝ ∞ v Ω)
    (φ : TestForm Ω) : act (hessianForm u) (act (hessianForm v) φ) =
      act (hessianForm v) (act (hessianForm u) φ) := by
  funext I J
  apply TestFunction.ext
  intro z
  suffices h : testAt (act (hessianForm u) (act (hessianForm v) φ)) z =
      testAt (act (hessianForm v) (act (hessianForm u) φ)) z from congrFun (congrFun h I) J
  simp only [actAt (smoothHessian hu).2,actAt (smoothHessian hv).2]
  let a := formAt (hessianForm u) z
  have ha : HasBidegree 1 1 a := fun K L h => hessDegree u K L
    (fun e => h (congrFun e z))
  change w a (w (∑ j, ∑ k, (Complex.I * partialZ j
    (partialZBar k (fun x => (v x : ℂ))) z) • formWedge (dz j) (dzBar k)) (testAt φ z)) =
      w _ (w a (testAt φ z))
  unfold formAt hessianForm
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,exchange a _ ha]

private lemma smoothPair (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hp : p + 2 ≤ n) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (du : ContDiffOn ℝ ∞ u Ω) (dv : ContDiffOn ℝ ∞ v Ω)
    (h : RecursiveProduct T [u,v] S) (φ : TestForm Ω) :
    S φ = T (act (hessianForm v) (act (hessianForm u) φ)) := by
  rw [RecursiveProduct] at h
  obtain ⟨A,M,hA,hm,he⟩ := h
  obtain ⟨ha,hc'⟩ := (recursiveExists hn ht hc [v] (by simpa using show p+1 ≤ n by omega)
    (by simpa using hv)).2 A hA
  rw [he]
  change M (dd φ) = _
  rw [smoothPotential hu du hm,smoothParts ha hc' du]
  rw [RecursiveProduct] at hA
  obtain ⟨B,N,hB,hN,hf⟩ := hA
  change B = T at hB
  subst B
  rw [hf]
  exact (smoothPotential hv dv hN (dd _)).trans (smoothParts ht hc dv _)

private lemma restrictBase (ht : PositiveCurrent p T) (hc : ClosedCurrent T) (h : V ≤ Ω) :
    ∃ A : Current V, PositiveCurrent p A ∧ ClosedCurrent A ∧ RestrictsCurrent T A := by
  let L : SmoothTest V ℂ →L[ℂ] SmoothTest Ω ℂ := TestFunction.monoCLM ℂ
  let E : TestForm V →L[ℂ] TestForm Ω := {
    toFun := fun φ I J => L (φ I J)
    map_add' := by intros; funext I J; exact map_add L _ _
    map_smul' := by intros; funext I J; exact map_smul L _ _
    cont := continuous_pi fun I => continuous_pi fun J =>
      L.continuous.comp ((continuous_apply J).comp (continuous_apply I)) }
  have e (φ : TestForm V) (z) : testAt (E φ) z = testAt φ z := by
    funext I J
    change (TestFunction.monoCLM ℂ (φ I J) : SmoothTest Ω ℂ) z = _
    simp [TestFunction.monoCLM_apply,h,testAt]
  have res : RestrictsCurrent T (T.comp E) := by
    intro φ ψ he
    change T (E φ) = T ψ
    congr 1
    funext I J
    apply TestFunction.ext
    intro z
    exact congrFun (congrFun ((e φ z).trans (he z).symm) I) J
  refine ⟨T.comp E,⟨⟨ht.1.1,ht.1.2.1,?_⟩,?_⟩,?_,res⟩
  · intro φ
    change T (E φ) = T (E _)
    rw [ht.1.2.2]
    congr 1
    funext I J
    change (if _ then L (φ I J) else 0) = L (if _ then φ I J else 0)
    split <;> simp
  · intro φ hφ
    apply ht.2 (E φ)
    refine ⟨fun I J hn => hφ.1 I J (fun he => hn (show L (φ I J) = 0 by rw [he,map_zero])),?_⟩
    intro z _
    change StronglyPositive _ (testAt (E φ) z)
    rw [e]
    by_cases hz : z ∈ V
    · exact hφ.2 z hz
    have hz' : testAt φ z = 0 := funext fun I => funext fun J =>
      outside (mt (@supportSub _ _ φ z) hz) I J
    rw [hz']
    exact ⟨0,Fin.elim0,Fin.elim0,fun k => Fin.elim0 k,by simp⟩
  · intro φ
    refine (res _ (testDel (E φ) + testDelBar (E φ)) ?_).trans (hc _)
    have h₁ : localRep ⊤ (realize (E φ)) (E φ) := fun _ _ _ _ => rfl
    have h₂ : localRep ⊤ (realize (E φ)) φ :=
      fun I J z _ => congrFun (congrFun (e φ z) I) J
    rw [delP,barB',delP,barB']
    intro z
    funext I J
    exact (h₁.d I J (show z ∈ (⊤ : Opens (Cn n)) from trivial)).symm.trans
      (h₂.d I J trivial)

private lemma localBound (hu : BoundedPSH Ω u) (h : V ≤ Ω) : BoundedPSH V u :=
  ⟨Clip.restrict hu.1 V.isOpen h, fun K hk hs => hu.2 K hk (hs.trans h)⟩

private lemma regularize (hK : IsCompact (closure (V : Set (Cn n))))
    (hs : closure (V : Set (Cn n)) ⊆ Ω) (hu : BoundedPSH Ω u) :
    ∃ f : ℕ → Cn n → ℝ, DecreasingPSH V (f,u) ∧
      ∀ k, BoundedPSH V (f k) ∧ ContDiffOn ℝ ∞ (f k) V := by
  obtain ⟨ρ,hρ⟩ := radialKernel n
  have hn : ∀ x ∈ Ω, ∃ a ∈ connectedComponentIn (Ω : Set _) x, (u a : EReal) ≠ ⊥ :=
    fun x hx => ⟨x,mem_connectedComponentIn hx,EReal.coe_ne_bot _⟩
  obtain ⟨d,hd,hpos,hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hl : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall hpos⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (small Ω.isOpen hK hs))
  let r := fun k : ℕ => d (k+N)
  let f := fun k => conv (fun x => ↑(u x)) ρ (r k)
  have sub (k : ℕ) : (V : Set (Cn n)) ⊆ smoothingRegion (Ω : Set (Cn n)) (r k) :=
    fun z hz => hN (k+N) (by omega) (subset_closure hz)
  have hV : V ≤ Ω := fun _ hz => hs (subset_closure hz)
  have hf (k) : BoundedPSH V (f k) ∧ ContDiffOn ℝ ∞ (f k) V := by
    obtain ⟨df,pf⟩ := psh hu.1 hn hρ (show 0 < r k from hpos _)
    refine ⟨⟨Clip.restrict pf V.isOpen (sub k),?_⟩,df.mono (sub k)⟩
    intro K hk h
    simpa only [Real.norm_eq_abs] using
      hk.exists_bound_of_continuousOn (df.continuousOn.mono (h.trans (sub k)))
  refine ⟨f,⟨fun k => (hf k).1.1,localBound hu hV,?_⟩,hf⟩
  intro z hz
  obtain ⟨mono,lim⟩ := ((regularization hu.1 hn).2 hρ).2.1 z (hV hz)
  refine ⟨fun i j hij => mono (a := r j) (b := r i) ⟨hpos _,sub j hz⟩
    ⟨hpos _,sub i hz⟩ (hd.antitone (Nat.add_le_add_right hij N)),?_⟩
  have hr : Tendsto r atTop (𝓝[>] 0) := hl.comp (tendsto_add_atTop_nat N)
  simpa only [f,conv,Function.comp_def,EReal.toReal_coe] using
    (EReal.tendsto_toReal (EReal.coe_ne_top _) (EReal.coe_ne_bot _)).comp (lim.comp hr)

private lemma swapPair (wc : Expected.weightedConvergence)
    (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    (hp : p + 2 ≤ n) (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (h : RecursiveProduct T [u,v] S) (g : RecursiveProduct T [v,u] R) : S = R := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨K,hK,hi,hs⟩ := exists_compact_between (compactSupport φ) Ω.isOpen (supportSub φ)
  let V : Opens (Cn n) := ⟨interior K,isOpen_interior⟩
  have hV : V ≤ Ω := interior_subset.trans hs
  have le : closure (V : Set _) ⊆ K := closure_minimal interior_subset hK.isClosed
  have hk := hK.of_isClosed_subset isClosed_closure le
  obtain ⟨A,ha,hd,hr⟩ := restrictBase ht hc hV
  obtain ⟨f,hf,df⟩ := regularize (V := V) hk (le.trans hs) hu
  obtain ⟨b,hb,db⟩ := regularize (V := V) hk (le.trans hs) hv
  obtain ⟨X,_,U,_,hx,hU,_,_,lx,_⟩ := wc hn ha hd (f,u) [(f,u),(b,v)] hp hf
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro _ (rfl|rfl) <;> assumption)
  obtain ⟨Y,_,W,_,hy,hW,_,_,ly,_⟩ := wc hn ha hd (f,u) [(b,v),(f,u)] hp hf
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro _ (rfl|rfl) <;> assumption)
  let ψ : TestForm V := fun I J => ⟨φ I J,(φ I J).contDiff,(φ I J).hasCompactSupport,
    (Set.subset_iUnion_of_subset I (Set.subset_iUnion_of_subset J (Set.Subset.refl _)) :
      tsupport (φ I J) ⊆ testSupport φ).trans hi⟩
  have loc {x y} (dx : BoundedPSH Ω x) (dy : BoundedPSH Ω y)
      {P : Current Ω} {B : Current V} (hP : RecursiveProduct T [x,y] P)
      (hB : RecursiveProduct A [x,y] B) : B ψ = P φ :=
    recursiveLocal hn hV ht hc ha hd hr [x,y] [x,y] hp
      (by simp [dx,dy]) (by simp [localBound dx hV,localBound dy hV])
      (.cons (fun _ _ => rfl) (.cons (fun _ _ => rfl) .nil)) P B hP hB ψ φ (fun _ => rfl)
  rw [← loc hu hv h hU,← loc hv hu g hW]
  refine tendsto_nhds_unique (lx ψ) ((ly ψ).congr fun k => ?_)
  rw [smoothPair hn ha hd hp (db k).1 (df k).1 (db k).2 (df k).2 (hy k),
    smoothPair hn ha hd hp (df k).1 (db k).1 (df k).2 (db k).2 (hx k),
    commute (df k).2 (db k).2]

private lemma pairTail {xs : List (Cn n → ℝ)} (e : ∃! A, RecursiveProduct T xs A)
    (h : RecursiveProduct T (u :: v :: xs) S) {A} (ha : RecursiveProduct T xs A) :
    RecursiveProduct A [u,v] S := by
  rw [RecursiveProduct] at h ⊢
  obtain ⟨B,M,hb,hm,he⟩ := h
  refine ⟨B,M,?_,hm,he⟩
  rw [RecursiveProduct] at hb ⊢
  obtain ⟨C,N,hc,hN,hf⟩ := hb
  exact ⟨C,N,by rw [RecursiveProduct]; exact e.unique hc ha,hN,hf⟩

private lemma permute (wc : Expected.weightedConvergence)
    (hn : 1 ≤ n) (ht : PositiveCurrent p T) (hc : ClosedCurrent T)
    {xs ys : List (Cn n → ℝ)} (e : xs.Perm ys) (hp : p + xs.length ≤ n)
    (hu : ∀ x ∈ xs, BoundedPSH Ω x)
    (h : RecursiveProduct T xs S) (g : RecursiveProduct T ys R) : S = R := by
  induction e generalizing S R with
  | nil => rw [RecursiveProduct] at h g; exact h.trans g.symm
  | cons x _ ih =>
    rw [RecursiveProduct] at h g
    obtain ⟨A,M,ha,hm,he⟩ := h
    obtain ⟨B,N,hb,hN,hf⟩ := g
    simp only [List.length_cons] at hp
    obtain rfl := ih (by omega) (fun y hy => hu y (List.mem_cons_of_mem _ hy)) ha hb
    obtain rfl := potentialUnique (hu x (by simp)) hm hN
    exact ContinuousLinearMap.ext fun φ => (he φ).trans (hf φ).symm
  | swap x y xs =>
    simp only [List.length_cons] at hp
    obtain ⟨ex,pos⟩ := recursiveExists hn ht hc xs (by omega)
      (fun z hz => hu z (by simp [hz]))
    obtain ⟨A,ha⟩ := ex.exists
    obtain ⟨ha',hd⟩ := pos A ha
    exact swapPair wc hn ha' hd (by omega) (hu y (by simp)) (hu x (by simp))
      (pairTail ex h ha) (pairTail ex g ha)
  | @trans xs ys zs e _ ih jh =>
    have hy : ∀ y ∈ ys, BoundedPSH Ω y := fun y h => hu y (e.mem_iff.mpr h)
    have hq : p + ys.length ≤ n := by rwa [← e.length_eq]
    obtain ⟨A,ha⟩ := (recursiveExists hn ht hc ys hq hy).1.exists
    exact (ih hp hu h ha).trans (jh hq hy ha g)

theorem productSymmetry_conditional :
    Expected.weightedConvergence → Expected.productSymmetry := by
  intro wc n hn Ω p T ht hc xs ys hp hu e S R h g
  obtain rfl := permute wc hn ht hc e hp hu h g
  exact ⟨rfl,fun _ hw _ _ => potentialUnique hw⟩

private lemma comboBound {a b x y C D : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ D) :
    |a*x+b*y| ≤ |a| * C + |b| * D := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

private lemma combo {a b : ℝ} (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : BoundedPSH Ω (fun z => a*u z + b*v z) := by
  constructor
  · have h := pshCombination Ω.isOpen (univ : Finset Bool) (fun i => if i then a else b)
      (fun i z => if i then (u z : EReal) else ↑(v z))
      (by intro i _; cases i <;> assumption)
      (by intro i _ _; cases i; exact hv.1; exact hu.1)
    simpa [Fintype.sum_bool,EReal.coe_add,EReal.coe_mul,add_comm] using h
  intro K hk hs
  obtain ⟨C,hC⟩ := hu.2 K hk hs
  obtain ⟨D,hD⟩ := hv.2 K hk hs
  exact ⟨_,fun z hz => comboBound (hC z hz) (hD z hz)⟩

private lemma linearPotential (hu : BoundedPSH Ω u) (hv : BoundedPSH Ω v)
    (a b : ℝ) (h : PotentialProduct u T S) (g : PotentialProduct v T R)
    (l : PotentialProduct (fun z => a*u z + b*v z) T Q) : Q = a • S + b • R := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨f,hf,-⟩ := approx (compactSupport φ) (supportSub φ) hu
  obtain ⟨d,hd,-⟩ := approx (compactSupport φ) (supportSub φ) hv
  obtain ⟨C,hC⟩ := hf.2.1
  obtain ⟨D,hD⟩ := hd.2.1
  have hg : ApproxOn (testSupport φ) (fun z => a*u z+b*v z)
      (fun k z => a*f k z+b*d k z) :=
    ⟨fun k => (contDiff_const.mul (hf.1 k)).add (contDiff_const.mul (hd.1 k)),
      ⟨_, fun k z hz => comboBound (hC k z hz) (hD k z hz)⟩,
      fun z hz => (tendsto_const_nhds.mul (hf.2.2 z hz)).add
        (tendsto_const_nhds.mul (hd.2.2 z hz))⟩
  change Q φ = a • S φ + b • R φ
  refine tendsto_nhds_unique (l.2 φ _ hg) (((h.2 φ f hf).const_smul a |>.add
    ((g.2 φ d hd).const_smul b)).congr ?_)
  intro k
  rw [← T.map_smul_of_tower,← T.map_smul_of_tower,← map_add]
  congr 1
  funext I J
  apply TestFunction.ext
  intro z
  change a • (scaleTest _ _ φ I J z) + b • (scaleTest _ _ φ I J z) = _
  simp only [scale_apply,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
  ring

private lemma linearWeight {M N L : Current Ω} (hw : BoundedPSH Ω u)
    (a b : ℝ) (h : PotentialProduct u S M) (g : PotentialProduct u R N)
    (l : PotentialProduct u (a • S + b • R) L) : L = a • M + b • N := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨f,hf,-⟩ := approx (compactSupport φ) (supportSub φ) hw
  exact tendsto_nhds_unique (l.2 φ f hf)
    (((h.2 φ f hf).const_smul a).add ((g.2 φ f hf).const_smul b))

theorem productLinear_conditional :
    Expected.weightedConvergence → Expected.productLinear := by
  intro wc n hn Ω p T ht hc xs ys u v a b hp hxy hu hv ha hb g
  have hg : BoundedPSH Ω g := combo hu hv ha hb
  refine ⟨hg,?_⟩
  intro S R Q hS hR hQ
  have len : p + (xs ++ ys).length ≤ n := by rw [List.length_append]; omega
  have ex := (recursiveExists hn ht hc (xs ++ ys) len hxy).1
  obtain ⟨A,hA⟩ := ex.exists
  have front {x : Cn n → ℝ} {B : Current Ω} (hx : BoundedPSH Ω x)
      (h : RecursiveProduct T (xs ++ x :: ys) B) :
      ∃ M, PotentialProduct x A M ∧ ∀ φ, B φ = currentDDcAction M φ := by
    have hx' : ∀ z ∈ x :: (xs ++ ys), BoundedPSH Ω z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hx
      exact hxy z hz
    obtain ⟨C,hC⟩ := (recursiveExists hn ht hc (x :: (xs ++ ys))
      (by simp only [List.length_cons,List.length_append]; omega) hx').1.exists
    have eq := permute wc hn ht hc List.perm_middle.symm
      (by simp only [List.length_cons,List.length_append]; omega) hx' hC h
    subst C
    rw [RecursiveProduct] at hC
    obtain ⟨D,M,hD,hM,he⟩ := hC
    obtain rfl := ex.unique hA hD
    exact ⟨M,hM,he⟩
  obtain ⟨M,hm,em⟩ := front hu hS
  obtain ⟨N,hn',en⟩ := front hv hR
  obtain ⟨L,hl,el⟩ := front hg hQ
  have eq : Q = a • S + b • R := by
    apply ContinuousLinearMap.ext
    intro φ
    change Q φ = a • S φ + b • R φ
    rw [el,em,en,linearPotential hu hv a b hm hn' hl]
    rfl
  rw [eq]
  exact ⟨rfl,fun _ hw _ _ _ => linearWeight hw a b⟩

end FourVolumes.AN05.BedfordTaylor

theorem _root_.«FourVolumes».«AN05».«BedfordTaylor».«decreasingContinuity» : _root_.«FourVolumes».«AN05».«Expected».«decreasingContinuity» :=
  @_root_.«FourVolumes».«AN05».«BedfordTaylor».«decreasingContinuity_conditional» (@_root_.«FourVolumes».«AN05».«BedfordTaylor».«weightedConvergence»)
theorem _root_.«FourVolumes».«AN05».«BedfordTaylor».«productLinear» : _root_.«FourVolumes».«AN05».«Expected».«productLinear» :=
  @_root_.«FourVolumes».«AN05».«BedfordTaylor».«productLinear_conditional» (@_root_.«FourVolumes».«AN05».«BedfordTaylor».«weightedConvergence»)
theorem _root_.«FourVolumes».«AN05».«BedfordTaylor».«productSymmetry» : _root_.«FourVolumes».«AN05».«Expected».«productSymmetry» :=
  @_root_.«FourVolumes».«AN05».«BedfordTaylor».«productSymmetry_conditional» (@_root_.«FourVolumes».«AN05».«BedfordTaylor».«weightedConvergence»)
