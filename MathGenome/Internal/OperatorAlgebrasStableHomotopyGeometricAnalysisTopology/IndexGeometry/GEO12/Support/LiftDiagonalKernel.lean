import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftDiagonalKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import Batteries.Tactic.OpenPrivate
noncomputable section
open JointExpansions.AN19 Set Filter Topology MeasureTheory
open scoped ContDiff
namespace IndexGeometry.GEO12.LiftDiagonalKernel
open Psi LiftApproximation LocalCalculus BundleCalculus
open private Germ Germ.sum Germ.atPoint germ_of_classical classical_of_germs diagonalSmooth
  outsideGerm expSub liftSupport from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

variable {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
  {ι : Type} [Fintype ι] {M : Manifold} {D T : SmoothBundle M ℂ}

def emptyKernel (B : FrameBundle A q) (R : FrameBundle A p) : BundleKernel B R :=
  CalculusRectangles.assemble B R (fun x : Empty => x.elim) (fun x => x.elim) (fun x => x.elim)

def total (K : ι → BundleKernel B R) : BundleKernel B R where
  val i j a b := ∑ t, (K t).val i j a b
  glue := by
    intro i j l s a b φ hφ
    obtain ⟨ψ,hψ,_⟩ := (emptyKernel B R).glue i j l s a b φ hφ
    refine ⟨ψ,hψ,?_⟩
    simp only [sum_apply]
    rw [Finset.sum_comm (f := fun c t => ∑ d, (K d).val l s c t (ψ c t))]
    simp_rw [show ∀ c, (∑ t, ∑ d, (K d).val l s t c (ψ t c)) =
      ∑ d, ∑ t, (K d).val l s t c (ψ t c) from fun _ => Finset.sum_comm]
    rw [Finset.sum_comm (f := fun c d => ∑ t, (K d).val l s t c (ψ t c))]
    apply Finset.sum_congr rfl
    intro d _
    obtain ⟨χ,hχ,e⟩ := (K d).glue i j l s a b φ hφ
    have he : χ = ψ := by
      funext u v
      exact DFunLike.ext' ((hχ u v).trans (hψ u v).symm)
    subst χ
    exact e.trans Finset.sum_comm

lemma totalOff {K : ι → BundleKernel B R} (h : ∀ j, BundleSmoothOffDiagonal (K j)) :
    BundleSmoothOffDiagonal (total K) := by
  intro i j a b
  choose f hf he using fun t => h t i j a b
  refine ⟨fun z => ∑ t, f t z, ContDiffOn.sum fun t _ => hf t,?_⟩
  intro φ hs
  simp only [total,sum_apply,Finset.sum_mul]
  rw [integral_finsetSum _ (fun t _ => MicrolocalInverse.pairIntegrable (hf t) φ hs)]
  exact Finset.sum_congr rfl fun t _ => he t φ hs

lemma totalActs (C : Presentation D T) {K : ι → BundleKernel C.src C.dst} {P : ι → Action D T}
    (h : ∀ t, Acts C (K t) (P t)) : Acts C (total K) (∑ t, P t) := by
  intro i j s hs u hu v
  change _ = pairSection C (fitsDst C) i v ((∑ t, P t) s)
  rw [LinearMap.sum_apply,map_sum]
  have he (t) : pairSection C (fitsDst C) i v (P t s) = bundleKernelAction (K t) i j u v :=
    (h t i j s hs u hu v).symm
  simp only [he,bundleKernelAction,total,sum_apply]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma smoothPrincipal (C : Presentation D T) {K : BundleKernel C.src C.dst} {P : Action D T}
    (hp : Acts C K P) (hk : SmoothKernel K) : PrincipalSymbol 1 P 0 := by
  have cl : ClassicalKernel 1 K :=
    ⟨hk.1, fun i a b => (Bolker.smooth_classical (hk.2 i a b) 1).1⟩
  obtain ⟨a,ha⟩ := BundleCalculus.principal cl
  refine ⟨C,K,a,hp,cl,ha,?_⟩
  intro i x hx ξ hn v
  have e : a i (C.atlas.chart i (C.base x),covector C i x ξ) = 0 := by
    ext u w
    exact ((ha.2 i _ ((C.atlas.chart i).map_source hx) _ (covector_ne C i hn) u w 0).mp
      ((Bolker.smooth_classical (hk.2 i u w) 1).2 (_,_) ((C.atlas.chart i).map_source hx))).symm
  unfold covector at e
  rw [e]
  simp

theorem finitePrincipal : Spec.finitePrincipal := by
  classical
  intro M hM D T ι inst P σ h
  obtain ⟨C⟩ := LocalCalculus.frames hM D T
  have good (t) : PrincipalSymbol 1 (P t) (σ t) := by
    rcases h t with h'|⟨⟨F,L,hp,hk⟩,e⟩
    · exact h'
    rw [e]
    exact smoothPrincipal F hp hk
  choose K a hp hk ha hs using fun t => presentSymbol C transport hM (good t)
  have hg (i) (x) (hx : x ∈ patch C.atlas i) (ξ) (u v) :
      Germ (diagonalKernel (total K) i u v) 1 x ξ (∑ t, a t i (x,ξ) u v) :=
    Germ.sum (L := fun t => diagonalKernel (K t) i u v) hx
      (fun t => germ_of_classical ((hk t).2 i u v) hx
        (fun hn c => ((ha t).2 i x hx ξ hn u v c).mp)) Finset.univ
  have ho := totalOff (K := K) fun t => (hk t).1
  have cl : ClassicalKernel 1 (total K) :=
    ⟨ho,fun i u v => classical_of_germs (diagonalSmooth ho i u v)
      fun x hx => ⟨_,hg i x hx 0 u v⟩⟩
  obtain ⟨b,hb⟩ := BundleCalculus.principal cl
  refine ⟨C,total K,b,totalActs C hp,cl,hb,?_⟩
  intro i x hx ξ hn v
  let z := C.atlas.chart i (C.base x)
  have hz : z ∈ patch C.atlas i := (C.atlas.chart i).map_source hx
  have hξ := covector_ne C i hn
  have e : b i (z,covector C i x ξ) = ∑ t, a t i (z,covector C i x ξ) := by
    ext u w
    simp only [Matrix.sum_apply]
    exact ((hb.2 i z hz _ hξ u w _).mp (Germ.atPoint (hg i z hz _ u w) hξ)).symm
  unfold covector z at e
  rw [e, map_sum, LinearMap.sum_apply]
  simp only [Finset.sum_apply,LinearMap.sum_apply,map_sum,hs _ i x hx ξ hn v]

theorem retained_of_diagonal (h : Spec.diagonalPrincipal) : Spec.retainedPrincipal := by
  intro hl M hM D T p q A a b ha ε hε C
  obtain ⟨_,_,hc⟩ := (hl A ha ∅ isCompact_empty).2
  exact h hM (hc ε hε).1 C

open KernelLimit ProperAction AmplitudeReduction Fredholm
variable {U : TopologicalSpace.Opens (E n)}

lemma localWeighted {d b : Sym n} (hd : PrincipalHomogeneous univ 1 d b)
    (w η : TestSpace U) :
    ∃ L : Kernel U, IsClassicalPsi 1 L ∧ kernelSupport L ⊆ tsupport w ×ˢ tsupport η ∧
      (∀ x ∈ U, ∀ ξ, ξ ≠ 0 → Change.PrincipalAt L 1 x ξ (w x * (η x * b (x,ξ)))) ∧
      ∀ u v : TestSpace U, kernelAction L u v =
        testPairing (fun t => w t * Op d (cutBy η (ambientTest u)) t) v := by
  obtain ⟨χ,g,hg,eg⟩ := hd
  have h := expSub (U := ⊤) (V := U) le_top hg
  obtain ⟨K,hK,_⟩ := distributionLimit (leftAmplitude h.1)
  have hl : HasLeftSymbol 1 K d := by
    refine ⟨h.1,K,hK,?_⟩
    rw [sub_self]
    exact ⟨0,contDiffOn_const,by intro φ; simp [kernelPairing]⟩
  obtain ⟨k,hk,he,_⟩ := regular (leftAmplitude h.1) hK
  have cl : IsClassicalPsi 1 K := by
    exact ⟨⟨⟨k,hk,he⟩,fun x hx => ⟨U,hx,K,⟨le_rfl,fun _ => rfl⟩,_,leftAmplitude h.1,hK⟩⟩,
      fun x hx => ⟨U,hx,d,⟨K,⟨le_rfl,fun _ => rfl⟩,hl⟩,χ,g,h⟩⟩
  let f : E n × E n → ℂ := fun z => w z.1 * η z.2
  have hf : ContDiffOn ℝ ∞ f (kernelDomain U) :=
    ((w.contDiff.comp contDiff_fst).mul (η.contDiff.comp contDiff_snd)).contDiffOn
  let L : Kernel U := K.comp (Parametrix.weightTest (U := kernelDomain U) hf)
  have hw := weightedEntry w.contDiff.contDiffOn η.contDiff.contDiffOn cl (L := L)
    (by
      intro φ ψ e
      apply congrArg K
      ext z
      change φ z * f z = ψ z
      rw [e,mul_comm])
  refine ⟨L,hw.1,?_,?_,?_⟩
  · intro z hz
    by_contra hn
    apply hz.2
    refine ⟨(kernelDomain U : Set _) ∩ (tsupport w ×ˢ tsupport η)ᶜ,
      ⟨(kernelDomain U).isOpen.inter ((isClosed_tsupport _).prod (isClosed_tsupport _)).isOpen_compl,
        inter_subset_left,?_⟩,hz.1,hn⟩
    intro φ hφ
    change K (Parametrix.weightTest (U := kernelDomain U) hf φ) = 0
    rw [show Parametrix.weightTest (U := kernelDomain U) hf φ = 0 by
      ext y
      change φ y * (w y.1 * η y.2) = 0
      by_contra hne
      have hm := right_ne_zero_of_mul hne
      exact (hφ (subset_tsupport φ (left_ne_zero_of_mul hne))).2
        ⟨subset_tsupport w (left_ne_zero_of_mul hm),subset_tsupport η (right_ne_zero_of_mul hm)⟩,
      map_zero]
  · intro x hx ξ hξ
    have pr : Change.PrincipalAt K 1 x ξ (b (x,ξ)) :=
      ⟨U,d,b,hx,⟨K,⟨le_rfl,fun _ => rfl⟩,hl⟩,⟨χ,g,h,fun y _ => eg y trivial⟩,rfl⟩
    exact (hw.2 x hx ξ hξ _ pr _).mpr (mul_assoc _ _ _).symm
  · intro u v
    trans kernelAction K (cutBy η (ambientTest u)) (cutBy w (ambientTest v))
    · apply congrArg K
      ext z
      change (v z.1 * u z.2) * (w z.1 * η z.2) = (v z.1 * w z.1) * (u z.2 * η z.2)
      ring
    rw [agreement h.1 hK]
    apply integral_congr_ae
    filter_upwards with t
    change _ * (v t * w t) = _
    ring

open Quantize
variable (hM : Closed M) (C : Presentation D T) (W : Cutoffs C.atlas) (k : W.I)

def Slot (w η : TestSpace (patch C.atlas (W.idx k))) (c : Fin D.rank) (r : Fin T.rank)
    (d : Sym M.dim) (K : BundleKernel C.src C.dst) :=
  (∀ i j a b φ, K.val i j a b φ ≠ 0 → ∃ z ∈ tsupport φ,
      unchartPair C.atlas i j z ∈ W.block k ×ˢ W.block k) ∧
  ∀ a b u v, kernelAction (diagonalKernel K (W.idx k) a b) u v =
    if a = r ∧ b = c then testPairing (fun t => w t * Op d (cutBy η (ambientTest u)) t) v else 0

lemma singletonSupported {K : BundleKernel C.src C.dst}
    (h : ∀ i j a b φ, K.val i j a b φ ≠ 0 → ∃ z ∈ tsupport φ,
      unchartPair C.atlas i j z ∈ W.block k ×ˢ W.block k) :
    ∃ L : W.I → BundleKernel C.src C.dst, W.Supported L ∧ L k = K := by
  classical
  refine ⟨fun t => if t = k then K else emptyKernel C.src C.dst,?_,ite_eq_left rfl⟩
  intro t
  by_cases ht : t = k
  · subst t
    simpa using h
  simp [ht,emptyKernel,CalculusRectangles.assemble]

lemma build {d b : Sym M.dim} (hd : PrincipalHomogeneous univ 1 d b)
    (w η : TestSpace (patch C.atlas (W.idx k))) (c : Fin D.rank) (r : Fin T.rank)
    (hw : tsupport w ⊆ tsupport (W.inCut k)) (he : tsupport η ⊆ tsupport (W.inCut k)) :
    ∃ K : BundleKernel C.src C.dst, ClassicalKernel 1 K ∧ Slot C W k w η c r d K ∧
      ∀ x ∈ patch C.atlas (W.idx k), ∀ ξ, ξ ≠ 0 → ∀ a j,
      Change.PrincipalAt (diagonalKernel K (W.idx k) a j) 1 x ξ
        (if a = r ∧ j = c then w x * (η x * b (x,ξ)) else 0) := by
  let F := fun (a : Fin T.rank) (j : Fin D.rank) => if a = r ∧ j = c then w else 0
  choose L cl hs hp ha using fun a j => localWeighted hd (F a j) η
  have hm (a j) : MapsTo (unchartPair C.atlas (W.idx k) (W.idx k))
      (kernelSupport (L a j)) (W.block k ×ˢ W.block k) := by
    intro z hz
    obtain ⟨h1,h2⟩ := hs a j hz
    refine ⟨liftSupport _ _ (hw ?_), liftSupport _ _ (he h2)⟩
    by_cases h : a = r ∧ j = c
    · simpa [F,h] using h1
    simp [F,h,tsupport] at h1
  obtain ⟨K,e,ho,hK⟩ := Extension.chartExtension C.src C.dst (W.idx k)
    (W.block k) (W.compact k) (W.block_subset k) L (fun a j => (cl a j).1.1) hm
  obtain ⟨J,hJ,ej⟩ := singletonSupported C W k hK
  have hc := chartExtensionClassical (m := 1) Change.conjugation hJ k
    (by rwa [ej]) (by rw [ej,e]; exact cl)
  rw [ej] at hc
  refine ⟨K,hc,⟨hK,?_⟩,?_⟩
  · intro a j u v
    rw [e,ha]
    split
    · next h => simp [F,h]
    · next h => simp [F,h,testPairing]
  · intro x hx ξ hn a j
    rw [e]
    by_cases h : a = r ∧ j = c <;> simpa [F,h] using hp a j x hx ξ hn

include hM in
lemma identify {K : BundleKernel C.src C.dst} {P : Action D T} {d b : Sym M.dim}
    {w η : TestSpace (patch C.atlas (W.idx k))} {c : Fin D.rank} {r : Fin T.rank}
    (hc : ClassicalKernel 1 K) (hs : Slot C W k w η c r d K)
    (pr : ∀ x ∈ patch C.atlas (W.idx k), ∀ ξ, ξ ≠ 0 → ∀ a j,
      Change.PrincipalAt (diagonalKernel K (W.idx k) a j) 1 x ξ
        (if a = r ∧ j = c then w x * b (x,ξ) else 0))
    (hp : Acts C K P) :
    ∃ σ, PrincipalSymbol 1 P σ ∧ EntrySymbol C (W.idx k) w c r b σ := by
  obtain ⟨a,σ,ha,hσ⟩ := intrinsic C hM hc
  refine ⟨σ,⟨C,K,a,hp,hc,ha,hσ⟩,?_⟩
  intro x ξ hn
  have inside (hx : C.base x ∈ (C.atlas.chart (W.idx k)).source) (v : D.fiber x) (l) :
      T.coord (C.center (W.idx k)) x (σ x ξ v) l =
        if l = r then w (C.atlas.chart (W.idx k) (C.base x)) *
          b (C.atlas.chart (W.idx k) (C.base x), covector C (W.idx k) x ξ) *
          D.coord (C.center (W.idx k)) x v c else 0 := by
    rw [hσ _ x hx ξ hn v,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,Fintype.sum_eq_single c]
    · have ht := (C.atlas.chart _).map_source hx
      have hξ := covector_ne C (W.idx k) hn
      erw [← (ha.2 _ _ ht _ hξ l c _).mp (pr _ ht _ hξ l c)]
      by_cases hl : l = r <;> simp [hl]
    intro j hj
    have ht := (C.atlas.chart _).map_source hx
    have hξ := covector_ne C (W.idx k) hn
    erw [← (ha.2 _ _ ht _ hξ l j _).mp (pr _ ht _ hξ l j)]
    simp [hj]
  refine ⟨?_,inside⟩
  intro hout
  ext v
  by_cases hx : C.base x ∈ (C.atlas.chart (W.idx k)).source
  · apply (T.coord (C.center (W.idx k)) x).injective
    funext l
    have hz := image_eq_zero_of_notMem_tsupport hout
    rw [liftCut,indicator_of_mem hx] at hz
    simp [inside hx v l,hz]
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  apply (T.coord (C.center i) x).injective
  obtain ⟨J,hJ,ej⟩ := singletonSupported C W k hs.1
  have ht := (C.atlas.chart i).map_source hi
  have no : (C.atlas.chart i).symm (C.atlas.chart i (C.base x)) ∉ W.block k := by
    rw [(C.atlas.chart i).left_inv hi]
    exact fun h => hx (W.block_subset k h)
  have hξ := covector_ne C i hn
  have hz : a i (C.atlas.chart i (C.base x),covector C i x ξ) = 0 := by
    ext u j
    have hg := Germ.atPoint (outsideGerm (m := 1) hJ k i _ ht no _ u j) hξ
    rw [ej] at hg
    exact ((ha.2 i _ ht _ hξ u j 0).mp hg).symm
  unfold covector at hz
  rw [hσ i x hi ξ hn v,hz]
  simp

open Sobolev.Scale SobolevCore
open BundleProductKernel (single)
open SymbolRules

section Comparison
variable {Q : Sobolev.Partition T univ} (R : Adapted hM C W k Q)
private lemma inputFormula (j : C.atlas.Index) (η : TestSpace (patch C.atlas j))
    (b : Fin D.rank) (f : D.sections) (t : E M.dim) :
    inputCut hM C f η b t = η t * chartComponent C D j f b t := by
  change η t * chartValue (fieldSection hM f.val) (C.center j) t b = _
  by_cases h : t ∈ tsupport η
  · obtain ⟨hh,eq⟩ := patchBack hM C j (η.tsupport_subset h)
    simp only [chartValue,dite_eq_left hh,fieldSection]
    change η t * (D.coord (C.center j) ((bundleChart D hM (C.center j)).symm t) (f.val _) b) = _
    rw [eq]
    rfl
  simp [image_eq_zero_of_notMem_tsupport h]

private lemma componentPair (i : C.atlas.Index) (r : Fin T.rank) (f : T.sections)
    (v : TestSpace (patch C.atlas i)) :
    pairSection C (fitsDst C) i (single r v) f = testPairing (chartComponent C T i f r) v := by
  unfold pairSection
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_eq_single r]
  · simp only [single,ite_true]
    rfl
  intro l hl
  simp [single,hl,testPairing]

private lemma componentSingle (W : BundleCalculus.Cutoffs C.atlas) (k : W.I)
    {Q : Sobolev.Partition T univ} (R : Adapted hM C W k Q) (f : T.sections)
    (hs : ∀ x, C.base x ∉ W.block k → f.val x = 0)
    (r : Fin T.rank) (d : E M.dim → ℂ)
    (ds : ∀ z, z ∉ patch C.atlas (W.idx k) → d z = 0)
    (hd : ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas (W.idx k),
      chartComponent C T (W.idx k) f l z = if l = r then d z else 0)
    (v : LiftApproximation.Tests M.dim) (l : Fin Q.count) (c : Fin T.rank) :
    pairSection C (fitsDst C) (R.j l) (single c (cutBy (R.η l) v)) f =
      if l = R.p ∧ c = r then testPairing d v else 0 := by
  rw [componentPair]
  have zero (i : C.atlas.Index) (z : E M.dim)
      (hz : (C.atlas.chart i).symm z ∉ W.block k) : chartComponent C T i f c z = 0 := by
    unfold chartComponent
    dsimp only
    rw [hs _ (by simpa using hz),map_zero]
    rfl
  by_cases hl : l = R.p
  · subst l
    have aligned (i : C.atlas.Index) (e : i = W.idx k)
        (η : TestSpace (patch C.atlas i))
        (h : ∀ x ∈ W.block k, BundleCalculus.liftCut C.atlas i η x = 1) :
        testPairing (chartComponent C T i f c) (cutBy η v) =
          if c = r then testPairing d v else 0 := by
      subst i
      by_cases hc : c = r
      · rw [ite_eq_left hc]
        apply integral_congr_ae
        filter_upwards with z
        change chartComponent C T _ f c z * (v z * η z) = d z * v z
        by_cases ht : z ∈ patch C.atlas (W.idx k)
        · have he := hd c z ht
          rw [ite_eq_left hc] at he
          rw [← he]
          by_cases hz : (C.atlas.chart (W.idx k)).symm z ∈ W.block k
          · have hh := h _ hz
            rw [BundleCalculus.liftCut,indicator_of_mem ((C.atlas.chart _).map_target ht),
              (C.atlas.chart _).right_inv ht] at hh
            rw [hh,mul_one]
          rw [zero _ _ hz,zero_mul,zero_mul]
        · simp [ds z ht,image_eq_zero_of_notMem_tsupport (fun h => ht (η.tsupport_subset h))]
      rw [ite_eq_right hc]
      unfold testPairing
      apply integral_eq_zero_of_ae
      filter_upwards with z
      change chartComponent C T _ f c z * (v z * η z) = 0
      by_cases ht : z ∈ patch C.atlas (W.idx k)
      · rw [hd c z ht,ite_eq_right hc,zero_mul]
      simp [image_eq_zero_of_notMem_tsupport (fun h => ht (η.tsupport_subset h))]
    simpa using aligned _ R.at_p _ (mainCut hM C W k R)
  rw [ite_eq_right (fun e => hl e.1)]
  unfold testPairing
  apply integral_eq_zero_of_ae
  filter_upwards with z
  change chartComponent C T _ f c z * (v z * R.η l z) = 0
  by_cases ht : z ∈ tsupport (R.η l)
  · rw [zero _ _ (R.away l hl z ht),zero_mul]
  simp [image_eq_zero_of_notMem_tsupport ht]

lemma adaptedExt {s t : T.sections}
    (h : ∀ l a (v : LiftApproximation.Tests M.dim),
      pairSection C (fitsDst C) (R.j l) (single a (cutBy (R.η l) v)) s =
        pairSection C (fitsDst C) (R.j l) (single a (cutBy (R.η l) v)) t) : s = t := by
  apply Subtype.ext
  funext x
  obtain ⟨l,hl⟩ : ∃ l, liftCut C.atlas (R.j l) (R.η l) (C.base x) ≠ 0 := by
    by_contra! hn
    simpa [hn] using R.one (C.base x)
  unfold liftCut at hl
  have hx := Set.mem_of_indicator_ne_zero hl
  rw [indicator_of_mem hx] at hl
  apply (T.coord (C.center (R.j l)) x).injective
  funext a
  let i := R.j l
  let F := fun (u : T.sections) (z : E M.dim) => chartComponent C T i u a z * R.η l z
  have smooth (u) : ContDiffOn ℝ ∞ (F u) (patch C.atlas i : Set _) := by
    apply ContDiffOn.mul _ (R.η l).contDiff.contDiffOn
    intro y hy
    exact ((coordSmooth u (C.domain i _ (back_mem C i hy)).2 a).comp y
      (smoothBack C hM i hy)).contDiffAt.contDiffWithinAt
  have pair (u) (v : TestSpace (patch C.atlas i)) :
      testPairing (F u) v = pairSection C (fitsDst C) i
        (single a (cutBy (R.η l) (ambientTest v))) u := by
    rw [componentPair]
    apply integral_congr_ae
    filter_upwards with z
    change chartComponent C T i u a z * R.η l z * v z = _ * (v z * R.η l z)
    ring
  have e := BundleProductKernel.Local.test_unique (U := patch C.atlas i)
    (smooth s) (smooth t) (fun v => by rw [pair,pair]; exact h l a _) _
      ((C.atlas.chart i).map_source hx)
  have eq := mul_right_cancel₀ hl e
  unfold chartComponent at eq
  dsimp only at eq
  erw [(C.atlas.chart i).left_inv hx, C.base.symm_apply_apply] at eq
  exact eq

def Matches (P : Action D T) (w η : TestSpace (patch C.atlas (W.idx k)))
    (c : Fin D.rank) (r : Fin T.rank) (d : Sym M.dim) :=
  ∀ (f : D.sections) l a (v : LiftApproximation.Tests M.dim),
    pairSection C (fitsDst C) (R.j l) (single a (cutBy (R.η l) v)) (P f) =
      if l = R.p ∧ a = r then
        testPairing (fun t => w t * Op d (inputCut hM C f η c) t) v else 0

lemma matchesSpecified {P : Action D T} {w η : TestSpace (patch C.atlas (W.idx k))}
    {c : Fin D.rank} {r : Fin T.rank} {d : Sym M.dim}
    (hp : ∀ f : D.sections,
      (∀ x, C.base x ∉ W.block k → (P f).val x = 0) ∧
      ∃ u : TestSpace (patch C.atlas (W.idx k)),
        (∀ z, u z = η z * chartComponent C D (W.idx k) f c z) ∧
        ∀ l : Fin T.rank, ∀ z ∈ patch C.atlas (W.idx k),
          chartComponent C T (W.idx k) (P f) l z = if l = r then w z * Op d u z else 0) :
    Matches hM C W k R P w η c r d := by
  intro f l a v
  obtain ⟨hs,u,hu,he⟩ := hp f
  have eq : u = inputCut hM C f η c := by
    ext z
    rw [hu,inputFormula]
  subst u
  exact componentSingle hM C W k R (P f) hs r _ (by
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport (fun h => hz (w.tsupport_subset h)),zero_mul]) he v l a

lemma opWeight (w : E n → ℂ) (d : Sym n) (u : TestSpace U) :
    Op (fun z => 1 * (w z.1 * d z)) u = fun t => w t * Op d u t := by
  funext t
  unfold Op inverseFourier
  rw [mul_left_comm (w t),← integral_const_mul (w t)]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  ring

lemma matchesDiagonal {P : Action D T} {c : Fin D.rank} {r : Fin T.rank} {d : Sym M.dim}
    {K : BundleKernel C.src C.dst} (hp : Acts C K P)
    (hs : Slot C W k (W.outCut k) (W.inCut k) c r d K) :
    Matches hM C W k R P (W.outCut k) (W.inCut k) c r d := by
  let F : BundleCalculus.Field C.atlas T.rank D.rank :=
    fun _ z a j => if a = r ∧ j = c then d z else 0
  have hf : PatchFormula C W k (fun _ => 1) F K := by
    refine ⟨hs.1,?_⟩
    intro a j u v
    rw [hs.2]
    by_cases h : a = r ∧ j = c
    · simp only [F,h,and_self,ite_true,opWeight]
    simp [F,h,Op,inverseFourier,testPairing]
  intro f l a v
  rw [patchPair hM C W k R f a v l hp hf]
  by_cases hl : l = R.p
  · rw [ite_eq_left hl,Fintype.sum_eq_single c]
    · by_cases ha : a = r
      · simp only [F,ha,hl,and_self,ite_true,opWeight]
      simp [F,ha,Op,inverseFourier,testPairing]
    intro j hj
    simp [F,hj,Op,inverseFourier,testPairing]
  simp [hl]

lemma matchesUnique {P P' : Action D T} {w η : TestSpace (patch C.atlas (W.idx k))}
    {c : Fin D.rank} {r : Fin T.rank} {d : Sym M.dim}
    (h : Matches hM C W k R P w η c r d) (h' : Matches hM C W k R P' w η c r d) : P = P' := by
  apply LinearMap.ext
  intro f
  exact adaptedExt hM C W k R fun l a v => (h f l a v).trans (h' f l a v).symm

theorem diagonalPrincipal : Spec.diagonalPrincipal := by
  intro M hM D T d b hd C W k c r P hP
  have hw : tsupport (W.outCut k) ⊆ tsupport (W.inCut k) := by
    intro x hx
    apply subset_tsupport
    change W.inCut k x ≠ 0
    rw [(W.around k _ hx).self_of_nhds]
    exact one_ne_zero
  obtain ⟨K,hc,hs,hpr⟩ := build C W k hd _ _ c r hw Subset.rfl
  obtain ⟨P',hp,_⟩ := LocalCalculus.action hM C hc
  obtain ⟨Q,⟨R⟩⟩ := adapted_exists hM C W k
  have e := matchesUnique hM C W k R (matchesDiagonal hM C W k R hp hs)
    (matchesSpecified hM C W k R hP)
  subst P'
  refine identify hM C W k hc hs ?_ hp
  intro x hx ξ hn a j
  have pr := hpr x hx ξ hn a j
  by_cases h : x ∈ tsupport (W.outCut k)
  · simpa [(W.around k x h).self_of_nhds] using pr
  simpa [image_eq_zero_of_notMem_tsupport h] using pr

theorem retainedPrincipal : Spec.retainedPrincipal := retained_of_diagonal diagonalPrincipal

lemma hit {K : BundleKernel C.src C.dst}
    {w η : TestSpace (patch C.atlas (W.idx k))} {c : Fin D.rank} {r : Fin T.rank} {d : Sym M.dim}
    (hs : Slot C W k w η c r d K)
    {i j : C.atlas.Index} {a b} {ψ : TestSpace (patch C.atlas i)} {φ : TestSpace (patch C.atlas j)}
    (hne : K.val i j a b (productTest ψ φ) ≠ 0) :
    (∃ x ∈ tsupport ψ, (C.atlas.chart i).symm x ∈ W.block k) ∧
    (∃ y ∈ tsupport φ, (C.atlas.chart j).symm y ∈ W.block k) := by
  obtain ⟨z,hz,h1,h2⟩ := hs.1 _ _ _ _ _ hne
  have sub : tsupport (productTest ψ φ) ⊆ tsupport ψ ×ˢ tsupport φ := by
    refine closure_minimal ?_ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro y h
    exact ⟨subset_tsupport ψ (left_ne_zero_of_mul h),subset_tsupport φ (right_ne_zero_of_mul h)⟩
  exact ⟨⟨_,(sub hz).1,h1⟩,⟨_,(sub hz).2,h2⟩⟩

lemma matchesGeneral {P : Action D T} {w η : TestSpace (patch C.atlas (W.idx k))}
    {c : Fin D.rank} {r : Fin T.rank} {d : Sym M.dim}
    {K : BundleKernel C.src C.dst} (hp : Acts C K P)
    (hs : Slot C W k w η c r d K)
    (hw : tsupport w ⊆ tsupport (W.inCut k)) (he : tsupport η ⊆ tsupport (W.inCut k)) :
    Matches hM C W k R P w η c r d := by
  intro f l a v
  rw [pairingSum hM C W k R hp,Fintype.sum_eq_single R.p]
  · by_cases hl : l = R.p
    · subst l
      have main (i : C.atlas.Index) (e : i = W.idx k)
          (ρ : TestSpace (patch C.atlas i)) (hρ : ∀ x ∈ W.block k, liftCut C.atlas i ρ x = 1) :
          (∑ j, K.val i i a j (productTest (cutBy ρ v) (inputCut hM C f ρ j))) =
          if a = r then testPairing (fun t => w t * Op d (inputCut hM C f η c) t) v else 0 := by
        subst i
        have one (x) (hx : x ∈ tsupport (W.inCut k)) : ρ x = 1 := by
          have hh := hρ _ (liftSupport _ _ hx)
          have ht := (W.inCut k).tsupport_subset hx
          rwa [liftCut,indicator_of_mem ((C.atlas.chart _).map_target ht),
            (C.atlas.chart _).right_inv ht] at hh
        have eq : cutBy η (ambientTest (inputCut hM C f ρ c)) = inputCut hM C f η c := by
          ext x
          change inputCut hM C f ρ c x * η x = _
          rw [inputFormula,inputFormula]
          by_cases hx : x ∈ tsupport η
          · rw [one _ (he hx),one_mul,mul_comm]
          simp [image_eq_zero_of_notMem_tsupport hx]
        change (∑ j, kernelAction (diagonalKernel K (W.idx k) a j)
          (inputCut hM C f ρ j) (cutBy ρ v)) = _
        rw [Fintype.sum_eq_single c]
        · rw [hs.2,eq]
          by_cases ha : a = r
          · simp only [ha,and_self,ite_true]
            apply integral_congr_ae
            filter_upwards with x
            change _ * (v x * ρ x) = _
            by_cases hx : x ∈ tsupport w
            · rw [one _ (hw hx),mul_one]
            simp [image_eq_zero_of_notMem_tsupport hx]
          simp [ha]
        intro j hj
        rw [hs.2]
        simp [hj]
      simpa using main _ R.at_p _ (mainCut hM C W k R)
    rw [ite_eq_right (fun h => hl h.1)]
    apply Finset.sum_eq_zero
    intro j _
    by_contra hn
    obtain ⟨x,hx,hb⟩ := (hit C W k hs hn).1
    apply R.away l hl x _ hb
    exact (show tsupport (cutBy (R.η l) v) ⊆ tsupport (R.η l) from
      closure_mono fun y hy => right_ne_zero_of_mul (show v y * R.η l y ≠ 0 from hy)) hx
  intro j hj
  apply Finset.sum_eq_zero
  intro b _
  by_contra hn
  obtain ⟨x,hx,hb⟩ := (hit C W k hs hn).2
  exact R.away j hj x (inputCut_sup hM C _ _ _ hx) hb
end Comparison

/-- Add a slot of weight zero to the partition. Its larger input cutoff
lets us use the adapted tests on any prescribed compact chart block. -/
def extra (V : Cutoffs A) (i : A.Index) (ρ : TestSpace (patch A i)) : Cutoffs A where
  I := Option V.I
  idx := fun t => t.elim i V.idx
  outCut := fun t => match t with
    | none => 0
    | some j => V.outCut j
  inCut := fun t => match t with
    | none => ρ
    | some j => V.inCut j
  nonneg := by
    rintro (_|j) x
    · exact ⟨rfl,le_refl _⟩
    exact V.nonneg j x
  unity := by
    intro x
    apply (Option.some_injective V.I |>.hasSum_iff ?_).mp
    · exact V.unity x
    rintro (_|j) h
    · change liftCut A i 0 x = 0
      simp [liftCut]
    exact (h ⟨j,rfl⟩).elim
  around := by
    rintro (_|j)
    · change ∀ t ∈ tsupport (⇑(0 : TestSpace (patch A i))), _
      simp [tsupport]
    exact V.around j
  finite := by
    intro x
    obtain ⟨s,hs,hf⟩ := V.finite x
    refine ⟨s,hs,((hf.image some).insert none).subset ?_⟩
    rintro (_|j) h
    · exact Or.inl rfl
    exact Or.inr ⟨j,h,rfl⟩

include hM in
lemma factoredWithin {d b : Sym M.dim} (hd : PrincipalHomogeneous univ 1 d b)
    {w η : TestSpace (patch C.atlas (W.idx k))} {c : Fin D.rank} {r : Fin T.rank}
    {P : Action D T} (hp : FactoredAction C (W.idx k) w η c r d P)
    (hw : tsupport w ⊆ tsupport (W.inCut k)) (he : tsupport η ⊆ tsupport (W.inCut k)) :
    ∃ σ, PrincipalSymbol 1 P σ ∧ EntrySymbol C (W.idx k) w c r (fun z => η z.1 * b z) σ := by
  obtain ⟨K,hc,hs,hpr⟩ := build C W k hd w η c r hw he
  obtain ⟨P',hp',_⟩ := LocalCalculus.action hM C hc
  obtain ⟨Q,⟨R⟩⟩ := adapted_exists hM C W k
  have sub : tsupport (liftCut C.atlas (W.idx k) w) ⊆ W.block k := by
    refine closure_minimal ?_ (W.compact k).isClosed
    intro x hx
    change liftCut C.atlas (W.idx k) w x ≠ 0 at hx
    unfold liftCut at hx
    have ht := mem_of_indicator_ne_zero hx
    rw [indicator_of_mem ht] at hx
    have hh := liftSupport (W.idx k) (W.inCut k) (hw (subset_tsupport w hx))
    rwa [(C.atlas.chart _).left_inv ht] at hh
  have e := matchesUnique hM C W k R (matchesGeneral hM C W k R hp' hs hw he)
    (matchesSpecified hM C W k R (P := P) (fun f =>
      ⟨fun x hx => (hp f).1 x (fun hy => hx (sub hy)),(hp f).2⟩))
  subst P'
  exact identify hM C W k hc hs hpr hp'

theorem factoredPrincipal : Spec.factoredPrincipal := by
  intro M hM D T d b hd C i w η c r P hp
  obtain ⟨V⟩ := BundleCalculus.cutoffs C.atlas
  obtain ⟨ρ,hρ⟩ := ProperAction.compact_cutoff (U := patch C.atlas i)
    (w.hasCompactSupport.union η.hasCompactSupport)
    (union_subset w.tsupport_subset η.tsupport_subset)
  have sub : tsupport w ∪ tsupport η ⊆ tsupport ρ := by
    intro x hx
    apply subset_tsupport
    change ρ x ≠ 0
    rw [(hρ x hx).self_of_nhds]
    exact one_ne_zero
  exact factoredWithin hM C (extra V i ρ) none hd hp
    (subset_union_left.trans sub) (subset_union_right.trans sub)

end IndexGeometry.GEO12.LiftDiagonalKernel
