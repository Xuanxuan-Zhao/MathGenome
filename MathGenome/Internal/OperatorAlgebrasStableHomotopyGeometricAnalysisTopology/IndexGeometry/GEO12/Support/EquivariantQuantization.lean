import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantQuantization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ExcisionKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrbitKernelTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.UniformPullbackAverage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.OrbitDiagonalAverage

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory Psi.Summand
open scoped _root_.Manifold ContDiff
open Set Excision Excision.KernelTransfer D01_02
set_option maxHeartbeats 1200000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
variable [ContMDiffSMul I M.model ∞ G M]

namespace Quantization
open Conjugation
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)

lemma sameOffZero {σ τ : D.Symb T} {P : D.Op T} (hp : Principal 0 P σ)
    (he : ∀ x ξ, ξ ≠ 0 → σ x ξ = τ x ξ) : Principal 0 P τ := by
  obtain ⟨C,K,r,hk,hc,hl,hr⟩ := hp
  refine ⟨C,K,r,hk,hc,hl,?_⟩
  intro i x hx ξ hn v
  rw [← hr i x hx ξ hn v]
  unfold extendSym
  rw [he x ξ hn]

lemma compressed (hc : Specs.IndexGeometry.GEO12.LocalCalculus.compression)
    (hm : Closed M) {σ : D.Symb T} {P : Psi.Action D.B T.B}
    (hp : Psi.PrincipalSymbol 0 P (extendSym σ)) :
    Principal 0 (compress D T P) σ := by
  apply sameOffZero (hc hm D T hp).1
  intro x ξ _
  apply LinearMap.ext
  intro v
  change T.project x (σ x ξ (D.project x v.val)).val = _
  rw [project_fixed,project_fixed]

def reduce (A : X.model.V →L[ℂ] Y.model.V) : HilbOp X Y :=
  X.transport Y (Y.ret.comp (A.comp X.incl.toContinuousLinearMap))

lemma reduce_realizes {A : X.model.V →L[ℂ] Y.model.V} {P : Psi.Action D.B T.B}
    (ha : Psi.ExtendsAction ν X.model Y.model P A) :
    Realizes X Y (compress D T P) (reduce X Y A) := by
  intro s
  have e := (Y.smooth.2.2 _ _).mp (ha s.val _ ((X.smooth.2.2 _ _).mpr (X.agrees s).symm))
  change Y.unitary.e (Y.ret (A (X.incl (X.unitary.e.symm (X.unitary.e (X.inc s)))))) =
    Y.unitary.e (Y.inc (T.proj (P s.val)))
  rw [ContinuousLinearEquiv.symm_apply_apply,← e]
  exact congrArg Y.unitary.e (Y.incl.injective ((Y.right _).trans (Y.agrees (T.proj (P s.val))).symm))

lemma reduce_continuous : Continuous (reduce X Y) := by
  unfold reduce InvariantSpace.transport
  fun_prop

lemma unique {A B : HilbOp X Y} {P : D.Op T}
    (ha : Realizes X Y P A) (hb : Realizes X Y P B) : A = B := by
  have hd : DenseRange X.embed :=
    X.unitary.e.surjective.denseRange.comp X.dense X.unitary.e.continuous
  exact ContinuousLinearMap.ext fun x => hd.induction_on x
    (isClosed_eq A.continuous B.continuous) (fun s => (ha s).trans (hb s).symm)

lemma compact (rem : Specs.IndexGeometry.GEO12.LocalCalculus.imageRemainder)
    (cmp : Specs.IndexGeometry.GEO12.Quantize.compact) (hm : Closed M)
    {σ : D.Symb T} {A B : HilbOp X Y} (hA : Quantization X Y σ A)
    (hB : Quantization X Y σ B) : IsCompactOperator (A-B) := by
  obtain ⟨P,hp,ha⟩ := hA
  obtain ⟨Q,hq,hb⟩ := hB
  obtain ⟨L,hl,hlc⟩ := cmp hm ν X.model Y.model (.inr ⟨_,rem hm hp hq,by norm_num⟩)
  have hr := reduce_realizes X Y hl
  have he : A-B = reduce X Y L := by
    apply unique X Y _ hr
    intro s
    rw [sub_apply,ha,hb,← map_sub]
    apply congrArg Y.embed
    change P s - Q s = T.proj ((P (D.proj s.val)).val - (Q (D.proj s.val)).val)
    have pr {R : Psi.Summand M} (u : R.sections) : R.proj u.val = u :=
      Subtype.ext (sub_eq_zero.mp u.property)
    rw [map_sub,pr,pr,pr]
  rw [he]
  exact ((((hlc.comp_clm X.incl.toContinuousLinearMap).clm_comp Y.ret).comp_clm
    X.unitary.e.symm.toContinuousLinearMap).clm_comp Y.unitary.e.toContinuousLinearMap)

lemma orbit_realizes {A : HilbOp X Y} {P : D.Op T}
    (ha : Realizes X Y P A) (g : G) :
    Realizes X Y ((Y.rep g).comp (P.comp (X.rep g⁻¹))) (orbit X.unitary.u Y.unitary.u A g) := by
  have eq {S : Psi.Summand M} {c : SummandAction (G := G) I S}
      (Z : InvariantSpace ν c) (k : G) (s : S.sections) :
      Z.unitary.u k (Z.embed s) = Z.embed (Z.rep k s) := by
    change Z.unitary.u k (Z.unitary.e (Z.inc s)) = Z.unitary.e _
    rw [Z.unitary.eq,Z.carries]
  intro s
  change Y.unitary.u g (A (X.unitary.u g⁻¹ (X.embed s))) = _
  rw [eq,ha,eq]
  rfl

lemma localized (hc : Specs.IndexGeometry.GEO12.LocalCalculus.compression)
    (loc : Specs.IndexGeometry.GEO12.Quantize.localized)
    (hm : Closed M) {σ : D.Symb T} (hs : Psi.HomogeneousSymbol 0 (extendSym σ))
    {K : Set M} {f : M → ℂ} (hf : ScalarOn M univ f) (hsu : tsupport f ⊆ K)
    (he : ∀ x ξ, ξ ≠ 0 → σ x ξ ≠ 0 → f x = 1) (hk : IsCompact K) :
    ∃ P : D.Op T, Principal 0 P σ ∧ SupportedIn P K := by
  obtain ⟨P,hp,hu⟩ := loc hm hs f f hf hf
  have hp' : Psi.PrincipalSymbol 0 P (extendSym σ) := by
    obtain ⟨C,L,r,h1,h2,h3,h4⟩ := hp
    refine ⟨C,L,r,h1,h2,h3,?_⟩
    intro i x hx ξ hn v
    rw [← h4 i x hx ξ hn v]
    by_cases hz : σ x ξ = 0
    · simp [extendSym,hz]
    · simp [he x ξ hn hz]
  refine ⟨_,compressed hc hm hp',fun s => ⟨?_,?_⟩⟩
  · apply closure_minimal _ hk.isClosed
    intro x hx
    apply hsu
    apply (hu s.val).1
    apply subset_closure
    intro h
    apply hx
    rw [(hc hm D T hp').2,h,map_zero]
  · intro h
    change T.proj (P s.val) = 0
    rw [(hu s.val).2 (h.mono_right hsu),map_zero]

end Quantization

theorem covariance : Spec.covariance := by
  intro L H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ M hm _ _ D T d ν a b X Y
  exact Conjugation.conjugate changeBase hm X Y

theorem compactDifference : Spec.compactDifference := by
  intro L H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ M hm _ _ D T d ν a b X Y σ A B
  exact Quantization.compact X Y LocalCalculus.imageRemainder Quantize.compact hm

namespace Quantization
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)

lemma exists_path (hc : Specs.IndexGeometry.GEO12.LocalCalculus.compression)
    (hom : Specs.IndexGeometry.GEO12.Quantize.homotopy)
    (hm : Closed M) (σ : ℝ → D.Symb T)
    (hs : Psi.SmoothPath 0 (fun t => extendSym (σ t))) :
    ∃ P : ℝ → D.Op T, ∃ A : ℝ → HilbOp X Y, ContinuousOn A (Icc 0 1) ∧
    ∀ t ∈ Icc (0:ℝ) 1, Principal 0 (P t) (σ t) ∧ Realizes X Y (P t) (A t) := by
  obtain ⟨P,hp,he⟩ := hom hm hs
  have hr : ∀ Z : Sobolev.Scale.Model d Y.partition (0-0),
      ∃ A : ℝ → X.model.V →L[ℂ] Z.V, ContinuousOn A (Icc 0 1) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Psi.ExtendsAction ν X.model Z (P t) (A t) := he ν X.model
  rw [sub_zero] at hr
  obtain ⟨A,ha,hA⟩ := hr Y.model
  exact ⟨fun t => compress D T (P t),fun t => reduce X Y (A t),
    (reduce_continuous X Y).comp_continuousOn ha,fun t ht =>
    ⟨compressed hc hm (hp t ht),reduce_realizes X Y (hA t ht)⟩⟩

lemma perturbIndex (ci : compactInvariantSpec) {A B : HilbOp X Y}
    (fa : IsFredholm A) (ea : Intertwines X.unitary.u Y.unitary.u A)
    (eb : Intertwines X.unitary.u Y.unitary.u B) (hc : IsCompactOperator (B-A)) :
    ∃ fb : IsFredholm B, index X.unitary.u Y.unitary.u B fb eb =
      index X.unitary.u Y.unitary.u A fa ea := by
  have he : Intertwines X.unitary.u Y.unitary.u (B-A) := by
    intro g v
    simp only [sub_apply,ea g v,eb g v,map_sub]
  have aux := ci G _ _ X.unitary.u Y.unitary.u A (B-A) fa ea he
    ((ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr hc)
  have eq : A + (B-A) = B := by abel
  rw [eq] at aux
  obtain ⟨fb,_,e⟩ := aux
  exact ⟨fb,e⟩

lemma fredholm_of_realization (reg : Spec.regularRealization)
    (hm : Closed M) {σ : D.Symb T} {A : HilbOp X Y}
    {P : D.Op T} (hp : Principal 0 P σ) (ha : Realizes X Y P A)
    (he : ∀ g s, P (X.rep g s) = Y.rep g (P s)) (hi : SymbolInvertible σ) :
    IsFredholm A := by
  obtain ⟨B,R,hB,_⟩ := reg hm X Y hp hi he
  have hb : Realizes X Y P (X.transport Y B) := by
    intro s
    change Y.unitary.e (B (X.unitary.e.symm (X.unitary.e (X.inc s)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,hB]
    rfl
  rw [unique X Y ha hb]
  exact R.fred
end Quantization

namespace Quantization
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)

lemma pathIndex (ci : compactInvariantSpec) (pi : pathInvariantSpec)
    (diff : ∀ {σ : D.Symb T} {A B : HilbOp X Y}, Quantization X Y σ A →
      Quantization X Y σ B → IsCompactOperator (A-B))
    (σ : ℝ → D.Symb T) (B : ℝ → HilbOp X Y) (cb : ContinuousOn B (Icc 0 1))
    (hB : ∀ t ∈ Icc (0:ℝ) 1, Quantization X Y (σ t) (B t) ∧ IsFredholm (B t) ∧
      Intertwines X.unitary.u Y.unitary.u (B t))
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1)
    (U V : HilbOp X Y)
    (hu : Quantization X Y (σ x) U) (hv : Quantization X Y (σ y) V)
    (eu : Intertwines X.unitary.u Y.unitary.u U) (ev : Intertwines X.unitary.u Y.unitary.u V) :
    ∃ (fu : IsFredholm U) (fv : IsFredholm V),
      index X.unitary.u Y.unitary.u U fu eu = index X.unitary.u Y.unitary.u V fv ev := by
  obtain ⟨fu,eqU⟩ := perturbIndex X Y ci (hB x hx).2.1 (hB x hx).2.2 eu (diff hu (hB x hx).1)
  obtain ⟨fv,eqV⟩ := perturbIndex X Y ci (hB y hy).2.1 (hB y hy).2.2 ev (diff hv (hB y hy).1)
  have eq := pi G _ _ X.unitary.u Y.unitary.u ((Icc (0:ℝ) 1).restrict B)
    (continuousOn_iff_continuous_domRestrict.mp cb)
    (fun t => (hB t t.property).2.1) (fun t => (hB t t.property).2.2) ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨fu,fv,eqU.trans (eq.trans eqV.symm)⟩

lemma orbitCompact (cb : ChangeBase)
    (diff : ∀ {σ : D.Symb T} {A B : HilbOp X Y}, Quantization X Y σ A →
      Quantization X Y σ B → IsCompactOperator (A-B))
    (hm : Closed M) {σ : D.Symb T} {A : HilbOp X Y}
    (hi : InvariantSymbol a b σ) (ha : Quantization X Y σ A) (g : G) :
    ExpandedFA.Compactness.IsCompactLinearMap
      (orbit X.unitary.u Y.unitary.u A g - A).toLinearMap := by
  apply (ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr
  refine diff ?_ ha
  obtain ⟨P,hp,hr⟩ := ha
  exact ⟨_,sameOffZero (Conjugation.conjugate cb hm X Y P σ hp g) (hi g),
    orbit_realizes X Y hr g⟩
end Quantization

namespace Quantization
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
lemma realizable (hm : Closed M) {σ : D.Symb T} {P : D.Op T} (hp : Principal 0 P σ) :
    ∃ A, Realizes X Y P A := by
  obtain ⟨A,hA⟩ := X.toZeroSpace.bounded Y.toZeroSpace hm hp
  exact ⟨X.transport Y A,(transportOperators X Y).2 A A |>.2.2 P hA⟩

lemma lift (hm : Closed M) {σ : D.Symb T} (hs : Psi.HomogeneousSymbol 0 (extendSym σ)) :
    ∃ A, Quantization X Y σ A := by
  obtain ⟨P,hp⟩ := Quantize.quantize hm hs
  have h := compressed LocalCalculus.compression hm hp
  obtain ⟨A,ha⟩ := realizable X Y hm h
  exact ⟨A,_,h,ha⟩

lemma difference (hm : Closed M) {σ : D.Symb T} {A B : HilbOp X Y} :
    Quantization X Y σ A → Quantization X Y σ B → IsCompactOperator (A-B) :=
  compact X Y LocalCalculus.imageRemainder Quantize.compact hm

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

lemma averageModuloCompact (av : strongAverageSpec) (hm : Closed M) :
    ∃ R : HilbOp X Y →L[ℂ] HilbOp X Y, ‖R‖ ≤ 1 ∧
      ∀ (σ : D.Symb T) (A : HilbOp X Y), InvariantSymbol a b σ → Quantization X Y σ A →
        (∀ v, R A v = ∫ g, orbit X.unitary.u Y.unitary.u A g v ∂μ) ∧
        Intertwines X.unitary.u Y.unitary.u (R A) ∧ IsCompactOperator (R A - A) ∧
        (IsFredholm A → IsFredholm (R A)) := by
  obtain ⟨R,hr,h⟩ := av μ X.unitary.u Y.unitary.u X.unitary.continuous Y.unitary.continuous
  refine ⟨R,hr,fun σ A hi ha => ⟨(h A).1,(h A).2.1,?_⟩⟩
  obtain ⟨hk,hf⟩ := (h A).2.2.2 (orbitCompact X Y changeBase (difference X Y hm) hm hi ha)
  exact ⟨(ExpandedFA.Compactness.compact_iff_isCompactOperator _).mp hk,hf⟩
end Quantization

open Quantization

theorem homotopy_of_average (avg : Spec.averageQuantization) : Spec.averageHomotopy := by
  intro av pi ci L H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ M hm _ _ D T d ν a b X Y σ hs hi
  obtain ⟨P,A,ca,hA⟩ := exists_path X Y LocalCalculus.compression Quantize.homotopy hm σ hs
  obtain ⟨R,_,hr⟩ := averageModuloCompact X Y μ av hm
  have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Averaged X Y μ (P t) (A t) (σ t) (R (A t)) ∧
      (SymbolInvertible (σ t) → IsFredholm (R (A t))) := by
    have hom : Psi.HomogeneousSymbol 0 (extendSym (σ t)) := by
      obtain ⟨C,r,h,_⟩ := hs
      exact ⟨C,r t,h t ht⟩
    obtain ⟨B,hB,_,hf⟩ := (avg av pi ci I μ hm X Y (σ t) (hi t ht) hom).2.1
      (P t) (A t) (hA t ht).1 (hA t ht).2
    have e : R (A t) = B := ContinuousLinearMap.ext fun v =>
      ((hr _ _ (hi t ht) ⟨P t,hA t ht⟩).1 v).trans (hB.1 v).symm
    rw [e]
    exact ⟨hB,hf⟩
  have cr := R.continuous.comp_continuousOn ca
  refine ⟨P,A,R ∘ A,ca,cr,fun t ht => ⟨(hA t ht).1,(hA t ht).2,hb t ht⟩,?_⟩
  intro he
  apply pathIndex X Y ci pi (difference X Y hm) σ (R ∘ A) cr
  intro t ht
  obtain ⟨⟨_,eq,Q,hq,hQ,_⟩,hf⟩ := hb t ht
  exact ⟨⟨Q,hq,hQ⟩,hf (he t ht),eq⟩


namespace Quantization
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)

lemma translatedSupport {K : Set M} {s : D.sections}
    (hk : ∀ g : G, ∀ x ∈ K, g • x ∈ K) (g : G) :
    (sectionSupport s.val ⊆ K → sectionSupport (X.rep g s).val ⊆ K) ∧
    (Disjoint (sectionSupport s.val) K → Disjoint (sectionSupport (X.rep g s).val) K) := by
  have sub : sectionSupport (X.rep g s).val ⊆
      (fun x => g⁻¹ • x) ⁻¹' sectionSupport s.val := by
    apply closure_minimal _ (isClosed_closure.preimage (backMap (M := M) I g).embedding.continuous)
    intro x hx
    apply subset_closure
    intro h
    apply hx
    change s.val.val (g⁻¹ • x) = 0 at h
    rw [X.translates,h,map_zero,map_zero]
    rfl
  constructor
  · intro H x hx
    simpa using hk g (g⁻¹ • x) (H (sub hx))
  · intro H
    exact disjoint_left.mpr fun x hx h => disjoint_left.mp H (sub hx) (hk _ _ h)

lemma embedInjective : Function.Injective X.embed := by
  intro s t h
  have e : X.inc s = X.inc t := X.unitary.e.injective h
  apply Subtype.ext
  apply X.smooth.1
  rw [← X.agrees,← X.agrees,e]

lemma detector
    (hd : Specs.IndexGeometry.GEO12.LocalCalculus.imageDifferential)
    (hc : Specs.IndexGeometry.GEO12.LocalCalculus.imageCutoff)
    (bounded : ∀ {P : T.Op T} {σ : T.Symb T}, Principal 0 P σ → ∃ A, Realizes Y Y P A)
    (hm : Closed M) {K : Set M} (hK : IsCompact K) :
    ∃ L : HilbOp Y Y, ∀ s, L (Y.embed s) = 0 ↔ sectionSupport s.val ⊆ K := by
  let := hm.1
  obtain ⟨f,hf,hs,_⟩ := hK.isClosed.isOpen_compl.exists_contMDiff_support_eq M.model (n := ⊤)
  let u := fun x => (f x : ℂ)
  have hu : ScalarOn M univ u := (Complex.ofRealCLM.contMDiff.comp hs).contMDiffOn
  have h := hd hm T T T.e
  rw [Nat.cast_zero] at h
  obtain ⟨F,J,hF,hJ,hp,_⟩ := hc hm h u u hu hu
  obtain ⟨L,hL⟩ := bounded hp
  have e (s : T.sections) : compress T T T.e.act s = s := by
    change T.proj (T.e.act s.val) = s
    have he : T.e.act s.val = s.val := sub_eq_zero.mp s.property
    rw [he]
    exact Subtype.ext he
  refine ⟨L,fun s => ?_⟩
  rw [hL,LinearMap.comp_apply,LinearMap.comp_apply,e,← map_zero Y.embed,
    (embedInjective Y).eq_iff]
  constructor
  · intro h
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    have hn' : f x ≠ 0 := show x ∈ Function.support f by rw [hf]; exact hn
    have hz := congrArg (fun t : T.sections => t.val.val x) h
    rw [hF,hJ] at hz
    exact (smul_ne_zero (show u x ≠ 0 by simpa [u] using hn') (smul_ne_zero (show u x ≠ 0 by simpa [u] using hn') hx)) hz
  · intro h
    have hj : J s = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      funext x
      rw [hJ]
      by_cases he : s.val.val x = 0
      · rw [he,smul_zero]; rfl
      have fz : f x = 0 := by
        by_contra hn
        exact (show x ∈ Kᶜ by rw [← hf]; exact hn) (h (subset_closure he))
      simp only [u,fz,Complex.ofReal_zero,zero_smul]
      rfl
    rw [hj,map_zero]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]

lemma integratedSupport {P Q : D.Op T} {A B : HilbOp X Y}
    (ha : Realizes X Y P A) (hb : Realizes X Y Q B)
    (eq : ∀ v, B v = ∫ g, orbit X.unitary.u Y.unitary.u A g v ∂μ)
    {K : Set M} (hk : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    (L : HilbOp Y Y) (hl : ∀ s, L (Y.embed s) = 0 ↔ sectionSupport s.val ⊆ K)
    (hp : SupportedIn P K) : SupportedIn Q K := by
  intro s
  have h (g : G) := orbit_realizes X Y ha g s
  have c : Continuous (fun g : G => orbit X.unitary.u Y.unitary.u A g (X.embed s)) :=
    Y.unitary.continuous.comp (continuous_id.prodMk (A.continuous.comp
      (X.unitary.continuous.comp (continuous_inv.prodMk continuous_const))))
  constructor
  · rw [← hl,← hb,eq,← L.integral_comp_comm (μ := μ) (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine (integral_congr_ae (g := fun _ => (0 : Y.unitary.V)) (ae_of_all μ ?_)).trans (integral_zero _ _)
    intro g
    rw [h,hl]
    exact (translatedSupport Y hk g).1 (hp _).1
  · intro hs
    apply embedInjective Y
    rw [map_zero,← hb,eq]
    refine (integral_congr_ae (g := fun _ => (0 : Y.unitary.V)) (ae_of_all μ ?_)).trans (integral_zero _ _)
    intro g
    rw [h,LinearMap.comp_apply,LinearMap.comp_apply,(hp _).2 ((translatedSupport X hk g⁻¹).2 hs),
      map_zero,map_zero]

lemma commute {Q : D.Op T} {B : HilbOp X Y} (hb : Realizes X Y Q B)
    (he : Intertwines X.unitary.u Y.unitary.u B) :
    ∀ g s, Q (X.rep g s) = Y.rep g (Q s) := by
  have h {S : Psi.Summand M} {c : SummandAction (G := G) I S}
      (Z : InvariantSpace ν c) (k : G) (s : S.sections) :
      Z.unitary.u k (Z.embed s) = Z.embed (Z.rep k s) := by
    change Z.unitary.u k (Z.unitary.e (Z.inc s)) = Z.unitary.e _
    rw [Z.unitary.eq,Z.carries]
  intro g s
  apply embedInjective Y
  rw [← hb,← h,he,hb,h]
end Quantization

/-- Classical realization with prescribed symbol of the vectorwise orbit integral. -/
def ClassicalIntegral : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {M : Manifold}, Closed M →
    ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (σ : D.Symb T),
    InvariantSymbol a b σ → Psi.HomogeneousSymbol 0 (extendSym σ) →
    ∀ A B : HilbOp X Y, Quantization X Y σ A →
    (∀ v, B v = ∫ g, orbit X.unitary.u Y.unitary.u A g v ∂μ) →
    Quantization X Y σ B

theorem average_of_classicalIntegral (integrate : ClassicalIntegral) : Spec.averageQuantization := by
  intro av _ _ L H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ M hm _ _ D T d ν a b X Y σ hi hs
  obtain ⟨R,_,hr⟩ := averageModuloCompact X Y μ av hm
  have averaged (P : D.Op T) (A : HilbOp X Y) (hp : Principal 0 P σ) (ha : Realizes X Y P A) :
      Averaged X Y μ P A σ (R A) ∧ IsCompactOperator (R A-A) ∧
        (SymbolInvertible σ → IsFredholm (R A)) := by
    obtain ⟨eq,inter,hk,_⟩ := hr σ A hi ⟨P,hp,ha⟩
    obtain ⟨Q,hq,hb⟩ := integrate I μ hm X Y σ hi hs A (R A) ⟨P,hp,ha⟩ eq
    have ec := commute X Y hb inter
    refine ⟨⟨eq,inter,Q,hq,hb,ec,?_⟩,hk,
      fredholm_of_realization X Y regularRealization hm hq hb ec⟩
    intro K hK inv hP
    obtain ⟨W,hW⟩ := detector Y LocalCalculus.imageDifferential LocalCalculus.imageCutoff
      (realizable Y Y hm) hm hK
    exact integratedSupport X Y μ ha hb eq inv W hW hP
  refine ⟨Quantization.lift X Y hm hs,fun P A hp ha => ⟨_,averaged P A hp ha⟩,?_⟩
  intro K hK _ f hf hsu he
  obtain ⟨P,hp,hsup⟩ := localized LocalCalculus.compression Quantize.localized hm hs hf hsu he hK
  obtain ⟨A,ha⟩ := realizable X Y hm hp
  exact ⟨P,A,_,hp,ha,hsup,(averaged P A hp ha).1⟩


namespace Quantization
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)

lemma scalePrincipal (hc : Specs.IndexGeometry.GEO12.LocalCalculus.imageCutoff)
    (hm : Closed M) {P : D.Op T} {σ : D.Symb T} (hp : Principal 0 P σ) (c : ℂ) :
    Principal 0 (c • P) (c • σ) := by
  obtain ⟨F,J,hF,hJ,h,_⟩ := hc hm hp (fun _ => c) (fun _ => 1)
    contMDiffOn_const contMDiffOn_const
  have hj (s : D.sections) : J s = s := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [hJ,one_smul]
  have hf : F.comp (P.comp J) = c • P := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hj,hF]
    rfl
  rw [hf] at h
  exact sameOffZero h fun x ξ _ => by simp

lemma sumPrincipal
    (add : ∀ {P Q : D.Op T} {σ τ : D.Symb T}, Principal 0 P σ → Principal 0 Q τ →
      Principal 0 (P+Q) (σ+τ))
    (hc : Specs.IndexGeometry.GEO12.LocalCalculus.imageCutoff)
    (hm : Closed M) {σ : D.Symb T} {P : D.Op T} (hp : Principal 0 P σ)
    (R : G → D.Op T) (h : ∀ g, Principal 0 (R g) σ)
    (w : G → ℂ) (s : Finset G) :
    Principal 0 (∑ g ∈ s, w g • R g) ((∑ g ∈ s, w g) • σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using scalePrincipal hc hm hp 0
  | @insert g s hg ih =>
    rw [Finset.sum_insert hg,Finset.sum_insert hg,add_smul]
    exact add (scalePrincipal hc hm (h g) _) ih

lemma finiteIntegral
    (add : ∀ {P Q : D.Op T} {σ τ : D.Symb T}, Principal 0 P σ → Principal 0 Q τ →
      Principal 0 (P+Q) (σ+τ))
    (hc : Specs.IndexGeometry.GEO12.LocalCalculus.imageCutoff)
    (cb : ChangeBase) [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (μ : Measure G) [IsProbabilityMeasure μ] (hm : Closed M)
    {σ : D.Symb T} (hi : InvariantSymbol a b σ) {A B : HilbOp X Y}
    (ha : Quantization X Y σ A)
    (eq : ∀ v, B v = ∫ g, orbit X.unitary.u Y.unitary.u A g v ∂μ) :
    Quantization X Y σ B := by
  obtain ⟨P,hp,hr⟩ := ha
  let R := fun g => (Y.rep g).comp (P.comp (X.rep g⁻¹))
  have h (g) : Principal 0 (R g) σ :=
    sameOffZero (Conjugation.conjugate cb hm X Y P σ hp g) (hi g)
  let w := fun g => (μ.real {g} : ℂ)
  have hw : ∑ g, w g = 1 := by
    have e := integral_fintype (μ := μ) (integrable_const (1:ℂ))
    simpa [w,Complex.real_smul] using e.symm
  have hq := sumPrincipal add hc hm hp R h w Finset.univ
  rw [hw,one_smul] at hq
  refine ⟨_,hq,fun s => ?_⟩
  rw [eq,integral_fintype Integrable.of_finite]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro g _
  rw [orbit_realizes X Y hr g s]
  exact (algebraMap_smul ℂ (μ.real {g}) (Y.embed (R g s))).symm
end Quantization

lemma addPrincipal
    (sub : ∀ {P Q : Psi.Action D.B T.B} {a b s : Psi.Symbol D.B T.B},
      Psi.PrincipalSymbol 0 P a → Psi.PrincipalSymbol 0 Q b →
      (∀ x ξ, ξ ≠ 0 → s x ξ = a x ξ - b x ξ) → Psi.PrincipalSymbol 0 (P-Q) s)
    (hc : Specs.IndexGeometry.GEO12.LocalCalculus.imageCutoff)
    (hm : Closed M) {P Q : D.Op T} {σ τ : D.Symb T}
    (hp : Principal 0 P σ) (hq : Principal 0 Q τ) : Principal 0 (P+Q) (σ+τ) := by
  have hn := Quantization.scalePrincipal hc hm hq (-1)
  have e : extendOp (P+Q) = extendOp P - extendOp ((-1:ℂ) • Q) := by
    apply LinearMap.ext
    intro s
    change (P (D.proj s) + Q (D.proj s)).val =
      (P (D.proj s)).val - ((-1:ℂ) • Q (D.proj s)).val
    erw [neg_one_smul ℂ (Q (D.proj s))]
    change (P (D.proj s)).val + (Q (D.proj s)).val = _ - -(Q (D.proj s)).val
    rw [sub_neg_eq_add]
  unfold Principal
  rw [e]
  apply sub hp hn
  intro x ξ _
  apply LinearMap.ext
  intro v
  simp [extendSym]

/-- For a finite group the Haar integral is a finite linear combination
in the classical calculus. No closure of classical operators is used. -/
theorem finiteClassicalIntegral [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (μ : Measure G) [IsProbabilityMeasure μ] (hm : Closed M)
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
    {σ : D.Symb T} (hi : InvariantSymbol a b σ) {A B : HilbOp X Y}
    (ha : Quantization X Y σ A)
    (eq : ∀ v, B v = ∫ g, orbit X.unitary.u Y.unitary.u A g v ∂μ) :
    Quantization X Y σ B := by
  letI := Fintype.ofFinite G
  exact finiteIntegral X Y (addPrincipal (LocalTriple.principalSub hm)
    LocalCalculus.imageCutoff hm) LocalCalculus.imageCutoff changeBase μ hm hi ha eq

end IndexGeometry.GEO12.Equivariant

end

noncomputable section
open JointExpansions.AN19 MeasureTheory Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Equivariant.LocalAverage
set_option maxHeartbeats 800000

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
  {I : ModelWithCorners ℝ D H} [TopologicalSpace G] [ChartedSpace H G]
variable {n : ℕ} {U : Opens (E n)} {m : ℝ}
  [IsManifold I ∞ G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsFiniteMeasure μ]

open BundleCalculus Change
variable {s t : ℕ} {A : SmoothAtlas n} {B : FrameBundle A t} {R : FrameBundle A s}
  {K : G → BundleKernel B R} {L : BundleKernel B R}

def Entries (μ : Measure G) (K : G → BundleKernel B R) (L : BundleKernel B R) : Prop :=
  ∀ i j a b, IntegralKernel (V := rectangle (patch A i) (patch A j)) μ
    (fun g => (K g).val i j a b) (L.val i j a b)

lemma glue [Nonempty G] (h : ∀ i j a b, ∃ T,
    IntegralKernel (V := rectangle (patch A i) (patch A j)) μ
      (fun g => (K g).val i j a b) T) : ∃ L, Entries μ K L := by
  choose T ht using h
  refine ⟨⟨T,?_⟩,ht⟩
  intro i j k l a b φ hφ
  obtain ⟨g₀⟩ := ‹Nonempty G›
  obtain ⟨ψ,hψ,_⟩ := (K g₀).glue i j k l a b φ hφ
  refine ⟨ψ,hψ,?_⟩
  have e (g : G) : (K g).val i j a b φ = ∑ c, ∑ d, (K g).val k l c d (ψ c d) := by
    obtain ⟨θ,hθ,e⟩ := (K g).glue i j k l a b φ hφ
    have eq : θ = ψ := by
      funext c d
      exact TestFunction.ext (fun z => congrFun ((hθ c d).trans (hψ c d).symm) z)
    rwa [eq] at e
  rw [(ht i j a b φ).2]
  simp_rw [e]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => (ht k l c d (ψ c d)).1))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun d _ => (ht k l c d (ψ c d)).1)]
  exact Finset.sum_congr rfl fun d _ => (ht k l c d (ψ c d)).2.symm

lemma Entries.action (h : Entries μ K L) (i j : A.Index) (u : Tests A j t) (v : Tests A i s) :
    Integrable (fun g => bundleKernelAction (K g) i j u v) μ ∧
    bundleKernelAction L i j u v = ∫ g, bundleKernelAction (K g) i j u v ∂μ := by
  have ht (a b) := h i j a b (productTest (v a) (u b))
  unfold bundleKernelAction
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (ht a b).1,?_⟩
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (ht a b).1))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => (ht a b).1)]
  exact Finset.sum_congr rfl fun b _ => (ht a b).2

def RegularOff (I : ModelWithCorners ℝ D H) (K : G → BundleKernel B R) : Prop :=
  ∀ i j a b, ∃ r : G → E n × E n → ℂ, Smooth I (off A i j) r ∧
    ∀ g (φ : RectangleTest (patch A i) (patch A j)), tsupport φ ⊆ off A i j →
      (K g).val i j a b φ = ∫ z, r g z * φ z

lemma Entries.regular (h : Entries μ K L) (hr : RegularOff I K) :
    BundleSmoothOffDiagonal L := by
  intro i j a b
  obtain ⟨r,hs,he⟩ := hr i j a b
  have ho : IsOpen (off A i j) := (unchartContinuous A i j).isOpen_inter_preimage
    (rectangle _ _).isOpen isClosed_diagonal.isOpen_compl
  refine ⟨mean μ r,hs.integral ho,?_⟩
  intro φ hφ
  rw [(h i j a b φ).2]
  simp_rw [fun g => he g φ hφ]
  exact (smoothPairing ho hs μ φ hφ).2.symm

lemma Entries.principal {ν : Measure G} [IsProbabilityMeasure ν] [Nonempty G]
    (h : Entries ν K L) (hr : RegularOff I K)
    (hd : ∀ i a b, IntegratesClassically ν m (fun g => diagonalKernel (K g) i a b))
    {f : BundleCalculus.Field A s t} (hf : ∀ g, Principal m (K g) f) :
    IsClassicalBundlePsi m L ∧ Principal m L f := by
  obtain ⟨g₀⟩ := ‹Nonempty G›
  choose T ht hc hp using hd
  have eq : T = diagonalKernel L := funext fun i => funext fun a => funext fun b =>
    ContinuousLinearMap.ext fun φ => ((ht i a b) φ).2.trans (h i i a b φ).2.symm
  rw [eq] at hc hp
  refine ⟨⟨h.regular hr,fun i a b => hc i a b⟩,(hf g₀).1,?_⟩
  intro i x hx ξ hn a b c
  obtain ⟨d,_,hd',hp⟩ := hp i a b x hx ξ hn
  have e : d = fun _ => f i (x,ξ) a b := funext fun g =>
    ((hf g).2 i x hx ξ hn a b _).mp (hd' g)
  rw [e,integral_const,probReal_univ,one_smul] at hp
  exact ⟨fun hc => hc.unique hp hn,fun he => he.symm ▸ hp⟩

open private diagonalSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

lemma bundleIntegral {ν : Measure G} [IsProbabilityMeasure ν] [Nonempty G]
    (he : ∀ i j a b, ∃ T, IntegralKernel (V := rectangle (patch A i) (patch A j)) ν
      (fun g => (K g).val i j a b) T)
    (hr : RegularOff I K)
    (hd : ∀ i a b x, x ∈ patch A i → ∃ (V : Opens (E n)) (h : V ≤ patch A i),
      x ∈ V ∧ IntegratesClassically ν m (fun g => restrictK (diagonalKernel (K g) i a b) h))
    {f : BundleCalculus.Field A s t} (hf : ∀ g, Principal m (K g) f) :
    ∃ L, Entries ν K L ∧ IsClassicalBundlePsi m L ∧ Principal m L f := by
  obtain ⟨L,hL⟩ := glue he
  refine ⟨L,hL,hL.principal hr ?_ hf⟩
  intro i a b
  refine localIntegral (R := diagonalKernel L i a b) (hL i i a b) ?_ (hd i a b)
  exact diagonalSmooth (hL.regular hr) i a b

end IndexGeometry.GEO12.Equivariant.LocalAverage
end

noncomputable section
open JointExpansions.AN19 MeasureTheory Filter Topology TopologicalSpace Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Equivariant.LocalAverage
set_option maxHeartbeats 800000

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
  {I : ModelWithCorners ℝ D H} [TopologicalSpace G] [ChartedSpace H G]
variable {n : ℕ} {U : Opens (E n)} {m : ℝ}
  [IsManifold I ∞ G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsFiniteMeasure μ]


open BundleCalculus.Extension
open private pull pullMap from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
abbrev TestsOn (V : Opens (Pair n)) := TestFunction V ℂ ⊤
variable {V W : Opens (Pair n)}

lemma cutoff {z : Pair n} (hz : z ∈ W) :
    ∃ ρ : TestsOn W, ∀ᶠ w in 𝓝 z, ρ w = 1 := by
  obtain ⟨X,hX,hzX,hW⟩ := exists_compact_between isCompact_singleton W.isOpen (singleton_subset_iff.mpr hz)
  obtain ⟨Y,hY,hzY,hYX⟩ := exists_compact_between isCompact_singleton isOpen_interior hzX
  obtain ⟨b,hb,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hY.isClosed hYX
  have sub : tsupport (fun x => (b x : ℂ)) ⊆ X := by
    apply closure_minimal _ hX.isClosed
    intro x hx
    have h : x ∈ Function.support b := fun e => hx (by simp [e])
    rw [hs] at h
    exact interior_subset h
  refine ⟨⟨_,Complex.ofRealCLM.contDiff.comp hb,
    hX.of_isClosed_subset (isClosed_tsupport _) sub, sub.trans hW⟩,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (hzY (mem_singleton z))] with y hy
  change (b y : ℂ) = 1
  simp [(he y).mp hy]

lemma multTest (ρ : TestsOn W) (hw : W ≤ V) (U : Opens (Pair n)) :
    ∃ C : TestsOn U →L[ℂ] TestsOn V, ∀ φ z, C φ z = ρ z * φ z := by
  obtain ⟨C,hC⟩ := pullMap (F := id) (V := U) W.isOpen hw (ρ.contDiff.contDiffOn)
    contDiffOn_id (by
      intro S _
      refine ⟨⟨_,ρ.hasCompactSupport⟩,ρ.tsupport_subset,fun φ => ?_⟩
      refine closure_minimal ?_ (isClosed_tsupport ρ)
      intro z hz
      change pull _ _ _ _ z ≠ 0 at hz
      unfold pull at hz
      by_cases h : z ∈ W
      · rw [indicator_of_mem h] at hz
        exact subset_tsupport ρ (left_ne_zero_of_mul hz)
      exact (hz (indicator_of_notMem h _)).elim)
  refine ⟨C,fun φ z => ?_⟩
  rw [hC]
  by_cases hz : z ∈ W
  · simp [pull,hz]
  have e : ρ z = 0 := Classical.byContradiction fun h => hz (ρ.tsupport_subset (subset_tsupport ρ h))
  simp [pull,hz,e]

def Good (μ : Measure G) (K : G → TestsOn V →L[ℂ] ℂ) (S : Set (Pair n)) : Prop :=
  ∃ (C : TestsOn V →L[ℂ] TestsOn V) (L : TestsOn V →L[ℂ] ℂ),
    (∀ φ z, φ z = 0 → C φ z = 0) ∧ (∀ z ∈ S, ∀ φ, C φ z = φ z) ∧
    IntegralKernel μ (fun g => (K g).comp C) L

lemma combine {K : G → TestsOn V →L[ℂ] ℂ}
    (h : ∀ z ∈ V, ∃ S ∈ 𝓝 z, Good μ K S) : ∃ L, IntegralKernel μ K L := by
  have aux (S : Compacts (Pair n)) (hs : (S : Set (Pair n)) ⊆ V) : Good μ K S := by
    refine S.isCompact.induction_on (p := Good μ K) ?_ ?_ ?_ ?_
    · exact ⟨0,0,by simp,by simp,fun φ => by simp⟩
    · rintro s t st ⟨C,L,hc,hl,e⟩
      exact ⟨C,L,hc,fun z hz => hl z (st hz),e⟩
    · rintro s t ⟨C,L,hc,hl,e⟩ ⟨D,M,hd,hm,f⟩
      let F := ContinuousLinearMap.id ℂ (TestsOn V) - C
      refine ⟨C + D.comp F,L + M.comp F,?_,?_,fun φ => ?_⟩
      · intro φ z hz
        have eq : F φ z = 0 := by simp [F,hz,hc φ z hz]
        simp [hc φ z hz,hd _ z eq]
      · rintro z (hz|hz) φ
        · have eq : F φ z = 0 := by simp [F,hl z hz φ]
          simp [hl z hz φ,hd _ z eq]
        simp [hm z hz,F]
      · have a := e φ
        have b := f (F φ)
        simp only [ContinuousLinearMap.comp_apply,add_apply,map_add] at a b ⊢
        exact ⟨a.1.add b.1,by rw [a.2,b.2,integral_add a.1 b.1]⟩
    · intro z hz
      obtain ⟨T,ht,e⟩ := h z (hs hz)
      exact ⟨T,mem_nhdsWithin_of_mem_nhds ht,e⟩
  choose C L hzero hc e using aux
  let R := TestFunction.limitCLM ℂ (fun φ : TestsOn V => ∫ g, K g φ ∂μ)
    (fun S hs => (L S hs).comp (TestFunction.ofSupportedInCLM ℂ hs)) (by
      intro S hs φ
      let ψ := TestFunction.ofSupportedIn hs φ
      have eq : C S hs ψ = ψ := TestFunction.ext fun z => by
        by_cases hz : z ∈ S
        · exact hc S hs z hz ψ
        have h0 : ψ z = 0 := Classical.byContradiction fun h₀ => hz (φ.tsupport_subset (subset_tsupport φ h₀))
        exact ((hzero S hs) ψ z h0).trans h0.symm
      have he := (e S hs ψ).2
      simp only [ContinuousLinearMap.comp_apply,eq] at he
      exact he.symm)
  refine ⟨R,fun φ => ⟨?_,rfl⟩⟩
  let S : Compacts (Pair n) := ⟨_,φ.hasCompactSupport⟩
  have eq : C S φ.tsupport_subset φ = φ := TestFunction.ext fun z => by
    by_cases hz : z ∈ tsupport φ
    · exact hc S φ.tsupport_subset z hz φ
    have h0 := image_eq_zero_of_notMem_tsupport hz
    exact ((hzero S φ.tsupport_subset) φ z h0).trans h0.symm
  have he := (e S φ.tsupport_subset φ).1
  simpa only [ContinuousLinearMap.comp_apply,eq] using he

open BundleCalculus
variable {s t : ℕ} {A : SmoothAtlas n} {B : FrameBundle A t} {R : FrameBundle A s}
  {K : G → BundleKernel B R}
open BundleCalculus.Extension Change
open private cutTransport transport transport_support wt move_smooth op moved from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus

lemma cross (hr : RegularOff I K)
    (hd : ∀ i x, x ∈ patch A i → ∃ (V : Opens (E n)) (h : V ≤ patch A i),
      x ∈ V ∧ ∀ a b, ∃ T, IntegralKernel (V := kernelDomain V) μ
        (fun g => restrictK (diagonalKernel (K g) i a b) h) T)
    (i j : A.Index) (a b) : ∃ T, IntegralKernel (V := box A (i,j)) μ
      (fun g => (K g).val i j a b) T := by
  apply combine
  intro z hz
  by_cases ho : z ∈ off A i j
  · have hO : IsOpen (off A i j) := (unchartContinuous A i j).isOpen_inter_preimage
      (rectangle _ _).isOpen isClosed_diagonal.isOpen_compl
    let W : Opens (Pair n) := ⟨_,hO⟩
    obtain ⟨ρ,hρ⟩ := cutoff (W := W) ho
    obtain ⟨C,hc⟩ := multTest ρ (show W ≤ box A (i,j) from fun _ h => h.1) (box A (i,j))
    obtain ⟨D,hd'⟩ := multTest ρ le_rfl (box A (i,j))
    obtain ⟨r,hs,e⟩ := hr i j a b
    obtain ⟨M,hm⟩ := smoothDistribution (V := W) (hs.integral (μ := μ) hO)
    refine ⟨{w | ρ w = 1},hρ,C,M.comp D,fun φ w hw => by rw [hc,hw,mul_zero],
      fun w hw φ => by rw [hc,show ρ w = 1 from hw,one_mul],fun φ => ?_⟩
    have eq : ⇑(C φ) = ⇑(D φ) := funext fun w => (hc φ w).trans (hd' φ w).symm
    have hφ : tsupport (C φ) ⊆ off A i j := by rw [eq]; exact (D φ).tsupport_subset
    simp only [ContinuousLinearMap.comp_apply,fun g => e g (C φ) hφ,eq,hm]
    exact smoothPairing hO hs μ (D φ) (D φ).tsupport_subset
  have same : (A.chart i).symm z.1 = (A.chart j).symm z.2 := by
    by_contra hn
    exact ho ⟨hz,hn⟩
  let J := (i,j)
  let P := (i,i)
  have hz' : z ∈ dom A P J := ⟨⟨hz.1,(A.chart i).map_target hz.1⟩,
    ⟨hz.2,by change (A.chart j).symm z.2 ∈ (A.chart i).source; rw [← same]; exact (A.chart i).map_target hz.1⟩⟩
  obtain ⟨V,hv,hx,ht⟩ := hd i z.1 hz.1
  have hm : move A P J z ∈ kernelDomain V := by
    change ((A.chart i) ((A.chart i).symm z.1),(A.chart i) ((A.chart j).symm z.2)) ∈ _
    rw [← same,(A.chart i).right_inv hz.1]
    exact ⟨hx,hx⟩
  obtain ⟨σ,hσ⟩ := cutoff (W := kernelDomain V) hm
  have cn := (move_smooth A P J).continuousOn.continuousAt ((op A P J).mem_nhds hz')
  obtain ⟨W,hW,hw,zw⟩ := mem_nhds_iff.mp (inter_mem ((op A P J).mem_nhds hz')
    (cn.preimage_mem_nhds hσ))
  obtain ⟨ρ,hρ⟩ := cutoff (W := ⟨W,hw⟩) zw
  have sub : W ⊆ box A J := fun w h => ⟨(hW h).1.1.1,(hW h).1.2.1⟩
  obtain ⟨C,hc⟩ := multTest ρ (V := box A J) sub (box A J)
  choose T hT using ht
  choose D hd' using fun c d => cutTransport B R J P (extendKernelTest hv σ) a b c d
  obtain ⟨M,hM⟩ := multTest σ le_rfl (box A P)
  let F := fun c d => M.comp (D c d)
  refine ⟨{w | ρ w = 1},hρ,C,∑ c, ∑ d, (T c d).comp ((F c d).comp C),
    fun φ w hw => by rw [hc,hw,mul_zero],
    fun w hw φ => by rw [hc,show ρ w = 1 from hw,one_mul],fun φ => ?_⟩
  have hs : tsupport (C φ) ⊆ W := by
    refine closure_minimal ?_ (isClosed_tsupport ρ) |>.trans ρ.tsupport_subset
    intro w h
    exact subset_tsupport ρ (left_ne_zero_of_mul (show ρ w * φ w ≠ 0 by rw [← hc]; exact h))
  have hs' : tsupport (C φ) ⊆ dom A P J := fun w h => (hW (hs h)).1
  have e (g : G) : (K g).val i j a b (C φ) =
      ∑ c, ∑ d, restrictK (diagonalKernel (K g) i c d) hv (F c d (C φ)) := by
    obtain ⟨ψ,hψ,e⟩ := (K g).glue i j i i a b (C φ) hs'
    rw [e]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [restrictK_apply]
    apply congrArg ((K g).val i i c d)
    apply TestFunction.ext
    intro w
    rw [hψ]
    have eq : (ψ c d) w = transport B R J P a b c d (C φ) w := by
      rw [hψ]
      change (dom A J P).indicator _ w = (dom A J P).indicator
        (fun y => wt B R J P a b c d y * C φ (move A J P y)) w
      by_cases h : w ∈ dom A J P
      · rw [indicator_of_mem h,indicator_of_mem h,wt,mul_right_comm]
        rfl
      rw [indicator_of_notMem h,indicator_of_notMem h]
    rw [← hψ,eq]
    change _ = M (D c d (C φ)) w
    rw [hM,hd']
    by_cases h : transport B R J P a b c d (C φ) w = 0
    · simp [h]
    obtain ⟨v,hh,rfl⟩ := transport_support B R a b c d (C φ) hs' (subset_tsupport _ h)
    have h1 : σ (move A P J v) = 1 := (hW (hs hh)).2
    erw [h1,one_mul,one_mul]
  simp only [ContinuousLinearMap.comp_apply,e,sum_apply]
  have hi (c d) := hT c d (F c d (C φ))
  refine ⟨integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (hi c d).1,?_⟩
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => (hi c d).1))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun d _ => (hi c d).1)]
  exact Finset.sum_congr rfl fun d _ => (hi c d).2

theorem averageBundle {ν : Measure G} [IsProbabilityMeasure ν] [Nonempty G]
    (hr : RegularOff I K)
    (hd : ∀ i x, x ∈ patch A i → ∃ (V : Opens (E n)) (h : V ≤ patch A i),
      x ∈ V ∧ ∀ a b, IntegratesClassically ν m (fun g => restrictK (diagonalKernel (K g) i a b) h))
    {f : BundleCalculus.Field A s t} (hf : ∀ g, Principal m (K g) f) :
    ∃ L, Entries ν K L ∧ IsClassicalBundlePsi m L ∧ Principal m L f := by
  refine bundleIntegral (cross hr ?_) hr ?_ hf
  · intro i x hx
    obtain ⟨V,h,hv,hk⟩ := hd i x hx
    refine ⟨V,h,hv,fun a b => ?_⟩
    obtain ⟨T,e,_⟩ := hk a b
    exact ⟨T,e⟩
  intro i a b x hx
  obtain ⟨V,h,hv,hk⟩ := hd i x hx
  exact ⟨V,h,hv,hk a b⟩

end IndexGeometry.GEO12.Equivariant.LocalAverage
end

noncomputable section
open JointExpansions.AN19 MeasureTheory Set
namespace IndexGeometry.GEO12.Equivariant.WeakAverage
open Psi Sobolev.Scale ClosedDuality Fredholm SobolevCore BundleCalculus
open P102.U4 (WholeTests testToSchwartz)
open BundleProductKernel (single)
open LocalCalculus (values pairSection fitsDst)
open private synth inj from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
set_option maxHeartbeats 1600000
variable {M : Manifold} {D T : SmoothBundle M ℂ} (hm : Closed M) (C : Psi.Presentation D T)
  {d : IndexGeometry.GEO12.PositiveDensity M} (ν : Sobolev.DensityMeasure d)
  {Q : Sobolev.Partition T univ} (Z : Sobolev.Scale.Model d Q 0)

def coordinates : Z.V →L[ℂ] Ambient (localization hm Q) T.rank :=
  LinearMap.mkContinuous ({
    toFun := mc hm Q Z
    map_add' := fun x y => by simpa using mc_comb hm Q Z x y 1 1
    map_smul' := fun c x => by
      have h : scalarHom ℂ c = c := by exact Complex.ext rfl rfl
      simpa [h] using mc_comb hm Q Z x x c 0 } : Z.V →ₗ[ℂ] _) (factor M.dim)
    (fun x => le_of_eq (mc_norm hm Q Z x))

def probe (l : Fin Q.count) (a : Fin T.rank) (v : WholeTests M.dim ℂ) : Z.V →L[ℂ] ℂ where
  toFun y := synth 0 ((factor M.dim)⁻¹ • coordinates hm Z y (l,a)) (testToSchwartz M.dim ℂ v)
  map_add' := by
    intro x y
    rw [map_add,PiLp.add_apply,smul_add]
    unfold synth
    rw [map_add]
    rfl
  map_smul' := by
    intro c x
    rw [map_smul,PiLp.smul_apply,smul_comm]
    unfold synth
    rw [map_smul]
    rfl
  cont := (CoordinateSobolev.synth_cont 0 (testToSchwartz M.dim ℂ v)).comp
    ((continuous_const (y := (factor M.dim)⁻¹)).smul ((PiLp.continuous_apply 2 _ (l,a)).comp (coordinates hm Z).continuous))

variable {W : Cutoffs C.atlas} {k : W.I} (R : Quantize.Adapted hm C W k Q)
include R in
lemma probe_eq (f : T.sections) (y : Z.V) (hy : Regular ν f.val (Z.e.symm y).val)
    (l : Fin Q.count) (a : Fin T.rank) (v : WholeTests M.dim ℂ) :
    probe hm Z l a v y = pairSection C (fitsDst C) (R.j l) (single a (cutBy (R.η l) v)) f := by
  let : CompactSpace (bundleAtlas T hm).Base := hm.1
  let u := chartMember hm Q 0 (Z.e.symm y)
  let χ := localCut hm Q l
  have hr : RepresentsSection (fieldSection hm (E := T) f.val) u.val :=
    regular_repr hm Q ν _ f hy
  change synth 0 ((factor M.dim)⁻¹ • factor M.dim •
    ((u.property (Q.center l) a χ).toLp _ : Hilbert M.dim)) _ = _
  rw [inv_smul_smul₀ (factor_pos M.dim).ne']
  erw [piece_raw _ _ (u.property (Q.center l) a χ) v,
    (JointAnalysis.AN11.localize_spec _ χ).2 v,eval_section hr a (cutBy χ v)]
  unfold pairSection
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fintype.sum_eq_single a]
  · simp only [single,if_true]
    apply integral_congr_ae
    filter_upwards with t
    change chartValue (fieldSection hm (E := T) f.val) (Q.center l) t a * (v t * χ t) =
      values C T (R.j l) f a t * (v t * R.η l t)
    erw [show χ t = R.η l t from congrFun (R.eq l).symm t,R.center l]
    by_cases h : t ∈ tsupport (R.η l)
    · have ht := Quantize.patchBack hm (LocalCalculus.reversePair C) (R.j l)
        ((R.η l).tsupport_subset h)
      apply congrArg (fun w : ℂ => w * (v t * R.η l t))
      have hh : t ∈ patch (bundleAtlas T hm) (C.center (R.j l)) := ht.1
      simp only [chartValue,hh,dif_pos]
      change Sobolev.complexify (T.coord _ ((bundleChart T hm (C.center (R.j l))).symm t)
        (f.val _) a) = _
      rw [show (bundleChart T hm (C.center (R.j l))).symm t =
        LocalCalculus.backPoint C (R.j l) t from ht.2]
      rfl
    · simp [image_eq_zero_of_notMem_tsupport h]
  · intro b hb
    simp [single,hb,testPairing]

include R in
lemma probe_ext (f : T.sections) (y : Z.V) (hy : Regular ν f.val (Z.e.symm y).val)
    (x : Z.V) (h : ∀ l a v, probe hm Z l a v x =
      pairSection C (fitsDst C) (R.j l) (single a (cutBy (R.η l) v)) f) : y = x := by
  apply mc_inj hm Q Z
  ext1 ⟨l,a⟩
  apply smul_right_injective _ (inv_ne_zero (factor_pos M.dim).ne')
  apply inj 0
  apply DFunLike.coe_injective
  apply (P102.U4.testToSchwartz_denseRange M.dim ℂ).equalizer
    (synth _ _).continuous (synth _ _).continuous
  exact funext fun v => (probe_eq hm C ν Z R f y hy l a v).trans (h l a v).symm

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]

include hm in
lemma sections {K : G → BundleKernel C.src C.dst} {L : BundleKernel C.src C.dst}
    {P : G → Psi.Action D T} {A : Psi.Action D T}
    (e : LocalAverage.Entries μ K L) (hp : ∀ g, Psi.Acts C (K g) (P g)) (ha : Psi.Acts C L A)
    (s : D.sections) (i : C.atlas.Index) (v : Tests C.atlas i T.rank) :
    pairSection C (fitsDst C) i v (A s) =
      ∫ g, pairSection C (fitsDst C) i v (P g s) ∂μ := by
  obtain ⟨J,w,hw,_,eq⟩ := LocalCalculus.section_decomposition C hm s
  let p := pairSection C (fitsDst C) i v
  have h (j : J) : Integrable (fun g => p (P g (w j))) μ ∧
      p (A (w j)) = ∫ g, p (P g (w j)) ∂μ := by
    obtain ⟨u,hu⟩ := LocalCalculus.input_tests C hm j.val (w j) (hw j)
    have t := e.action i j.val u v
    have a (g : G) : bundleKernelAction (K g) i j.val u v = p (P g (w j)) :=
      hp g i j.val _ (hw j) u hu v
    have b : bundleKernelAction L i j.val u v = p (A (w j)) := ha i j.val _ (hw j) u hu v
    simp_rw [a,b] at t
    exact t
  rw [← eq]
  simp only [map_sum]
  rw [integral_finsetSum _ fun j _ => (h j).1]
  exact Finset.sum_congr rfl fun j _ => (h j).2

include hm in
lemma compare [Nonempty M] {B : Sobolev.Partition T univ} (Y : Sobolev.Scale.Model d B 0)
    (f : T.sections) (y : Y.V) (hy : Regular ν f.val (Y.e.symm y).val)
    (u : G → T.sections) (w : G → Y.V) (hw : Integrable w μ)
    (hu : ∀ g, Regular ν (u g).val (Y.e.symm (w g)).val)
    (h : ∀ i v, pairSection C (fitsDst C) i v f =
      ∫ g, pairSection C (fitsDst C) i v (u g) ∂μ) :
    y = ∫ g, w g ∂μ := by
  obtain ⟨W⟩ := BundleCalculus.cutoffs C.atlas
  obtain ⟨z⟩ := ‹Nonempty M›
  have hn : Nonempty W.I := by
    by_contra! h0
    have t := (W.unity (C.base z)).tsum_eq
    simp at t
  obtain ⟨k⟩ := hn
  obtain ⟨Q,⟨R⟩⟩ := Quantize.adapted_exists hm C W k
  obtain ⟨Z⟩ := model_exists (d := d) hm Q 0
  obtain ⟨F,hF⟩ := Quantize.changePartition hm Y Z
  have inj : Function.Injective F := by
    intro x y e
    apply Y.e.symm.injective
    apply Subtype.ext
    rw [← hF,← hF,e]
  apply inj
  apply probe_ext hm C ν Z R f _ (by rw [hF]; exact hy)
  intro l a v
  change (probe hm Z l a v |>.comp F) (∫ g, w g ∂μ) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hw,h]
  apply integral_congr_ae
  exact ae_of_all _ fun g => probe_eq hm C ν Z R (u g) (F (w g))
    (by rw [hF]; exact hu g) l a v

end IndexGeometry.GEO12.Equivariant.WeakAverage
end
noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory Psi.Summand
open scoped _root_.Manifold ContDiff
open Set Excision Excision.KernelTransfer D01_02
set_option maxHeartbeats 1200000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
variable [ContMDiffSMul I M.model ∞ G M]
open JointExpansions.AN19

namespace Quantization
variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]

def conjugated (P : D.Op T) (g : G) : D.Op T := (Y.rep g).comp (P.comp (X.rep g⁻¹))

lemma realizesIntegral [Nonempty M] (hm : Closed M)
    {P : D.Op T} {A B : HilbOp X Y} (ha : Realizes X Y P A)
    (eq : ∀ v, B v = ∫ g, orbit X.unitary.u Y.unitary.u A g v ∂μ)
    (C : Psi.Presentation D.B T.B) {K : G → BundleKernel C.src C.dst}
    {J : BundleKernel C.src C.dst} {Q : Psi.Action D.B T.B}
    (e : LocalAverage.Entries μ K J)
    (hp : ∀ g, Psi.Acts C (K g) (extendOp (conjugated X Y P g)))
    (hq : Psi.Acts C J Q) : Realizes X Y (compress D T Q) B := by
  intro s
  let U := Y.incl.toContinuousLinearMap.comp Y.unitary.e.symm.toContinuousLinearMap
  let v := fun g => orbit X.unitary.u Y.unitary.u A g (X.embed s)
  have hv : Integrable v μ := by
    have c : Continuous v :=
      Y.unitary.continuous.comp (continuous_id.prodMk (A.continuous.comp
        (X.unitary.continuous.comp (continuous_inv.prodMk continuous_const))))
    exact c.integrable_of_hasCompactSupport (.of_compactSpace _)
  let f := fun g => extendOp (conjugated X Y P g) s.val
  have he (g) : Y.coord (f g) = U (v g) := by
    have pr : D.proj s.val = s := Subtype.ext (sub_eq_zero.mp s.property)
    change Y.coord (conjugated X Y P g (D.proj s.val)).val =
      Y.incl (Y.unitary.e.symm (orbit X.unitary.u Y.unitary.u A g (X.embed s)))
    rw [pr,orbit_realizes X Y ha g]
    change _ = Y.incl (Y.unitary.e.symm (Y.unitary.e (Y.inc (conjugated X Y P g s))))
    rw [ContinuousLinearEquiv.symm_apply_apply,Y.agrees]
  have h := WeakAverage.compare hm C ν Y.model (Q s.val) (Y.coord (Q s.val))
    ((Y.smooth.2.2 _ _).mpr rfl) f (fun g => U (v g)) (U.integrable_comp hv)
    (fun g => (Y.smooth.2.2 _ _).mpr (he g))
    (WeakAverage.sections hm C e hp hq s.val)
  rw [U.integral_comp_comm hv,show (∫ g, v g ∂μ) = B (X.embed s) from (eq _).symm] at h
  change _ = Y.unitary.e (Y.inc (T.proj (Q s.val)))
  rw [← Y.retr,h]
  change _ = Y.unitary.e (Y.ret (Y.incl (Y.unitary.e.symm _)))
  rw [Y.left,ContinuousLinearEquiv.apply_symm_apply]

end Quantization

open Quantization

/-- The averaged chart kernel realizes the vectorwise integral and has the
original invariant principal symbol. -/
theorem classicalIntegral : ClassicalIntegral := by
  intro L H G _ _ _ I _ _ _ _ _ _ _ _ _ μ _ _ M hm _ _ D T d ν a b X Y σ hi hs A B hA eq
  obtain ⟨P,hp,ha⟩ := hA
  by_cases hn : Nonempty M
  case neg =>
    refine ⟨P,hp,fun s => ?_⟩
    have e : s = 0 := Subtype.ext (Subtype.ext (funext fun z => (hn ⟨z⟩).elim))
    rw [e,map_zero,map_zero,map_zero,map_zero]
  have h (g : G) : Psi.PrincipalSymbol 0 (extendOp (conjugated X Y P g)) (extendSym σ) :=
    sameOffZero (Conjugation.conjugate changeBase hm X Y P σ hp g) (hi g)
  obtain ⟨C,J,f,hj,hc,hl,hf⟩ := hp
  choose K r hk hck hr he using fun g => LocalCalculus.presentSymbol C LocalCalculus.transport hm (h g)
  have common (g : G) : Psi.Leading 0 (K g) f := by
    refine ⟨hl.1,?_⟩
    intro i x hx ξ hξ u v c
    rw [(hr g).2 i x hx ξ hξ u v c,LocalCalculus.sameField C (he g) hf i x hx ξ hξ]
  have ho : LocalAverage.RegularOff I K :=
    OrbitGeometry.regularOff I μ hm X Y σ hi hs P C J hj hc K hk hck
  have hd := orbitDiagonalAverage I μ hm X Y σ hi hs P C J hj hc K hk hck
  obtain ⟨R,e,cl,pr⟩ := LocalAverage.averageBundle ho hd common
  obtain ⟨Q,hq,_⟩ := LocalCalculus.action hm C cl
  have hQ : Psi.PrincipalSymbol 0 Q (extendSym σ) := ⟨C,R,f,hq,cl,pr,hf⟩
  exact ⟨_,compressed LocalCalculus.compression hm hQ,realizesIntegral X Y μ hm ha eq C e hk hq⟩

/-- Haar averaging preserves the classical symbol and invariant two-sided support. -/
theorem averageQuantization : Spec.averageQuantization :=
  average_of_classicalIntegral classicalIntegral

/-- A smooth invariant symbol path admits a norm-continuous equivariant lift.
On elliptic paths the index is independent of the chosen equivariant quantizations. -/
theorem averageHomotopy : Spec.averageHomotopy :=
  homotopy_of_average averageQuantization

end IndexGeometry.GEO12.Equivariant
end
