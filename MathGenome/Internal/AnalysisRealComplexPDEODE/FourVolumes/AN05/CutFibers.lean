import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DimensionDrop
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CutFibers
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DerivativeAvoidance
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.Metrizable.Uniformity

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RankPieces
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SectionTopology
/-!
# Cutting every positive-dimensional fiber branch

We use finite samples in place of jets. Stein separation gives interpolation at
any finite list of distinct points. On a rank r product chart, compare r+2
samples on the same fiber. Locally in the base the resulting r+1 differences
vary by an invertible matrix of perturbation coefficients. The coefficients
giving zero differences somewhere on a compact base have measure zero.

Testing a countable basis in the free variables excludes local constancy on
positive-dimensional product fibers. Charts without free variables contribute
at most countably many points per level. A branch has a smooth relatively open
patch away from the other branches, so it cannot be contained in those points.
-/

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology Set Metric
namespace FourVolumes.AN05.Cut
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false
variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y]
  [SecondCountableTopology Y] {r : ℕ}

lemma localResidual (S : Set Y) (p : E → Y → Prop)
    (h : ∀ y ∈ S, ∃ W ∈ 𝓝 y, ∀ᶠ b in residual E, ∀ z ∈ W, z ∈ S → p b z) :
    ∀ᶠ b in residual E, ∀ y ∈ S, p b y := by
  choose W hw hp using h
  obtain ⟨t,ct,ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' W hw
  have H := (eventually_countable_ball ct).2 (fun i _ => hp i.val i.property)
  filter_upwards [H] with b hb y hy
  obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (ht hy)
  exact hb i hi y hyi hy

open scoped Ring
open MeasureTheory

/-- The bad coefficients lie in the image of the map solving the linear system. -/
lemma avoidCompact (K : Set (Cn r)) (hk : IsCompact K) (G : E → Cn r → Cn (r+1))
    (hc : Continuous fun p : E × K => G p.1 p.2)
    (hd : ∀ b, DifferentiableOn ℂ (G b) K)
    (T : E → Cn (r+1) → E) (ht : ∀ b, Continuous (T b)) (hz : ∀ b, T b 0 = b)
    (M : Cn r → Cn (r+1) →L[ℂ] Cn (r+1))
    (dm : DifferentiableOn ℂ M K) (hm : ∀ z ∈ K, IsUnit (M z))
    (he : ∀ b c z, z ∈ K → G (T b c) z = G b z + M z c) :
    ∀ᶠ b in residual E, ∀ z ∈ K, G b z ≠ 0 := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  apply residual_of_dense_open
  · have eq : {b | ∀ z ∈ K, G b z ≠ 0} =
        (Prod.fst '' {p : E × K | G p.1 p.2 = 0})ᶜ := by
      ext b
      simp [Set.mem_image, Subtype.exists]
    rw [eq]
    exact (isClosedMap_fst_of_compactSpace _ (isClosed_eq hc continuous_const)).isOpen_compl
  intro b
  rw [mem_closure_iff_nhds]
  intro V hv
  let f := fun z => (M z)⁻¹ʳ (-G b z)
  have df : DifferentiableOn ℂ f K := fun z h =>
    ((dm z h).inverse (hm z h)).clm_apply ((hd b z h).neg)
  have null := Avoidance.nullImage le_rfl df
  have nb : T b ⁻¹' V ∈ 𝓝 (0 : Cn (r+1)) :=
    (ht b).continuousAt.preimage_mem_nhds (by rwa [hz])
  obtain ⟨c,hcV,hcK⟩ := Set.not_subset.mp (show ¬ T b ⁻¹' V ⊆ f '' K from
    fun h => (volume.measure_pos_of_mem_nhds nb).not_ge ((measure_mono h).trans null.le))
  refine ⟨T b c,hcV,fun z h hzero => hcK ⟨z,h,?_⟩⟩
  rw [he b c z h] at hzero
  unfold f
  rw [neg_eq_iff_add_eq_zero.mpr hzero]
  change ((M z)⁻¹ʳ * M z) c = c
  rw [Ring.inverse_mul_cancel _ (hm z h)]
  rfl

section
variable [AddCommGroup E] [Module ℂ E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]

/-- Surjectivity at a single base point provides directions that work nearby. -/
lemma sampleAvoid (B : Set (Cn r)) (o : IsOpen B) (a : Cn r → Cn (r+1))
    (L : Cn r → E →ₗ[ℂ] Cn (r+1))
    (da : DifferentiableOn ℂ a B) (dl : ∀ b, DifferentiableOn ℂ (fun z => L z b) B)
    (cl : Continuous fun p : E × B => L p.2 p.1)
    (sur : ∀ z ∈ B, Function.Surjective (L z)) :
    ∀ᶠ b in residual E, ∀ z ∈ B, a z + L z b ≠ 0 := by
  apply localResidual
  intro x hx
  choose s hs using fun i : Fin (r+1) => sur x hx (Pi.single i 1)
  let M := fun z => ∑ i : Fin (r+1),
    (ContinuousLinearMap.smulRightL ℂ (Cn (r+1)) (Cn (r+1))
      (ContinuousLinearMap.proj i)) (L z (s i))
  have dm : DifferentiableOn ℂ M B := by
    apply DifferentiableOn.fun_sum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℂ (Cn (r+1)) (Cn (r+1))
      (ContinuousLinearMap.proj i)).differentiable.comp_differentiableOn (dl (s i))
  have app (z) (c : Cn (r+1)) : M z c = ∑ i, c i • L z (s i) := by
    unfold M
    rw [sum_apply]
    rfl
  have mx : M x = 1 := by
    ext c j
    rw [app, Finset.sum_apply]
    simp [hs, Pi.single_apply]
  have un : ∀ᶠ z in 𝓝 x, IsUnit (M z) :=
    (dm.continuousOn.continuousAt (o.mem_nhds hx)).eventually
      (Units.isOpen.eventually_mem (show IsUnit (M x) by rw [mx]; exact isUnit_one))
  obtain ⟨K,⟨hKn,hk⟩,hK⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem (o.mem_nhds hx) un)
  have sub : K ⊆ B := fun _ h => (hK h).1
  refine ⟨K,hKn,?_⟩
  have cc : Continuous fun p : E × K => a p.2 + L p.2 p.1 :=
    ((da.continuousOn.mono sub).domRestrict.comp continuous_snd).add
      (cl.comp (continuous_fst.prodMk ((continuous_inclusion sub).comp continuous_snd)))
  have av := avoidCompact K hk (fun b z => a z + L z b) cc
    (fun b => (da.add (dl b)).mono sub)
    (fun b c => b + ∑ i, c i • s i) (by intro b; fun_prop) (by simp)
    M (dm.mono sub) (fun _ h => (hK h).2)
    (by intro b c z _; simp [app, add_assoc])
  exact av.mono fun _ h z hz _ => h z hz
end

section
variable [AddCommGroup E] [Module ℂ E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
  {d : ℕ}

/-- Sample r+2 points from each basic open subset of the free variables. -/
lemma productAvoid (B : Set (Cn r)) (D : Set (Cn d)) (o : IsOpen B) (od : IsOpen D)
    [Nontrivial (Cn d)] (a : Cn d → Cn r → ℂ) (L : Cn d → Cn r → E →ₗ[ℂ] ℂ)
    (da : ∀ y ∈ D, DifferentiableOn ℂ (a y) B)
    (dl : ∀ y ∈ D, ∀ b, DifferentiableOn ℂ (fun z => L y z b) B)
    (cl : ∀ y ∈ D, Continuous fun p : E × B => L y p.2 p.1)
    (sur : ∀ z ∈ B, ∀ f : Fin (r+2) → Cn d, MapsTo f univ D → Function.Injective f →
      ∀ v : Cn (r+2), ∃ b, ∀ i, L (f i) z b = v i) :
    ∀ᶠ b in residual E, ∀ z ∈ B, ∀ y ∈ D, ∀ c : ℂ,
      ¬ ∀ᶠ w in 𝓝 y, a w z + L w z b = c := by
  have H : ∀ᶠ b in residual E, ∀ W ∈ countableBasis (Cn d), W.Nonempty → W ⊆ D →
      ∀ z ∈ B, ∀ c : ℂ, ¬ ∀ w ∈ W, a w z + L w z b = c := by
    apply (eventually_countable_ball (countable_countableBasis _)).2
    intro W hw
    by_cases h : W.Nonempty ∧ W ⊆ D
    · obtain ⟨⟨y,hy⟩,sub⟩ := h
      let e := Set.Infinite.natEmbedding W
        (infinite_of_mem_nhds y (((isBasis_countableBasis _).isOpen hw).mem_nhds hy))
      let f : Fin (r+2) → Cn d := fun i => (e i.val).val
      have hf (i) : f i ∈ D := sub (e i.val).property
      have fi : Function.Injective f := fun i j hij =>
        Fin.ext (e.injective (Subtype.ext hij))
      let A := fun z (i : Fin (r+1)) => a (f i.succ) z - a (f 0) z
      let M := fun z => LinearMap.pi fun i : Fin (r+1) => L (f i.succ) z - L (f 0) z
      have av : ∀ᶠ b in residual E, ∀ z ∈ B, A z + M z b ≠ 0 := by
        apply sampleAvoid B o A M
        · exact differentiableOn_pi.mpr fun i => (da _ (hf i.succ)).sub (da _ (hf 0))
        · exact fun b => differentiableOn_pi.mpr fun i =>
            (dl _ (hf i.succ) b).sub (dl _ (hf 0) b)
        · exact continuous_pi fun i => (cl _ (hf i.succ)).sub (cl _ (hf 0))
        · intro z hz v
          obtain ⟨b,hb⟩ := sur z hz f (fun i _ => hf i) fi (Fin.cons 0 v)
          refine ⟨b,funext fun i => ?_⟩
          change L (f i.succ) z b - L (f 0) z b = _
          simp [hb]
      filter_upwards [av] with b hb _ _ z hz c eq
      apply hb z hz
      ext i
      change a (f i.succ) z - a (f 0) z + (L (f i.succ) z b - L (f 0) z b) = (0 : ℂ)
      rw [sub_add_sub_comm,eq _ (e i.succ.val).property,eq (f 0) (e 0).property,sub_self]
    · exact Eventually.of_forall fun _ h₁ h₂ => (h ⟨h₁,h₂⟩).elim
  filter_upwards [H] with b hb z hz y hy c eq
  obtain ⟨W,hw,h,sub⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp
    (inter_mem (od.mem_nhds hy) eq)
  exact hb W hw ⟨y,h⟩ (fun _ m => (sub m).1) z hz c (fun _ m => (sub m).2)
end

open TopCat.Presheaf SpaceCharts
variable {X : TopCat.{0}} {A : ComplexSpace X} {U : Opens X} {k m d : ℕ}

def res (A : ComplexSpace X) (x : X) : analyticStalk A.ring x →+* ℂ :=
  (chartAlgebra (A.cover x).choose_spec.choose
    ⟨x,(A.cover x).choose_spec.choose_spec⟩).2.choose

def ev (A : ComplexSpace X) (x : U) : Scalars A.ring U →+* ℂ :=
  (res A x.val).comp (germ A.ring.obj U x.val x.property).hom

lemma ev_eq (s : Scalars A.ring U) (x : U) : ev A x s = sectionValue A s x := by
  let h := (A.cover x.val).choose_spec
  let e := h.choose
  let y : e.domain := ⟨x.val,h.choose_spec⟩
  let t := germ A.ring.obj U x.val x.property s
  exact (congrArg (res A x.val) (e.onto y t).choose_spec.symm).trans
    ((chartAlgebra e y).2.choose_spec.2.1 _)

lemma scalarGerm (A : ComplexSpace X) (x : U) (c : ℂ) :
    germ A.ring.obj U x.val x.property (A.scalar U c) =
      globalGerm A (A.scalar ⊤ c) x.val := by
  rw [← A.natural (homOfLE (show U ≤ ⊤ from le_top)),germ_res_apply]; rfl

lemma evalScalar (A : ComplexSpace X) (x : U) (c : ℂ) : ev A x (A.scalar U c) = c := by
  let h := (A.cover x.val).choose_spec
  let y : h.choose.domain := ⟨x.val,h.choose_spec⟩
  change res A x.val (germ A.ring.obj U x.val x.property (A.scalar U c)) = _
  rw [scalarGerm,← scalarGerm A y]
  exact (chartAlgebra h.choose y).2.choose_spec.2.2.1 c

lemma res_proj (e : AnalyticChart A.toLocalComplexSheaf k) (x : e.domain)
    (g : germRing (e.coord x)) : res A x.val (e.proj x g) = germValue _ g := by
  let h := (A.cover x.val).choose_spec
  let y : h.choose.domain := ⟨x.val,h.choose_spec⟩
  let c := germValue (e.coord x) g
  let t := germ A.ring.obj e.domain x.val x.property (A.scalar e.domain c)
  have hn : ¬IsUnit (e.proj x g - t) := by
    apply ((chartAlgebra e x).2.choose_spec.2.2.2.1 _).mp
    rw [map_sub,(chartAlgebra e x).2.choose_spec.2.1,
      (chartAlgebra e x).2.choose_spec.2.2.1, sub_self]
  have z : res A x.val (e.proj x g - t) = 0 :=
    ((chartAlgebra h.choose y).2.choose_spec.2.2.2.1 _).mpr hn
  rw [map_sub,sub_eq_zero] at z
  exact z.trans (evalScalar A x c)

lemma localRep (e : AnalyticChart A.toLocalComplexSheaf k) (x : e.domain)
    (hx : x.val ∈ U) (s : Scalars A.ring U) :
    ∃ f : Cn k → ℂ, DifferentiableAt ℂ f (e.coord x) ∧
      (∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ f z) ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y.val ∈ U, sectionValue A s ⟨y.val,hy⟩ = f (e.coord y) := by
  obtain ⟨V,f,hf,W,j,i,hw,eq⟩ := sectionExtension e x U hx s
  have h : e.coord x ∈ V := (eq ⟨x.val,hw⟩).choose
  have df : ∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ f z :=
    (V.isOpen.eventually_mem h).mono fun z hz =>
      (powerDifferentiable hf).differentiableAt (V.isOpen.mem_nhds hz)
  refine ⟨f,df.self_of_nhds,df,?_⟩
  filter_upwards [(continuous_subtype_val.tendsto x).eventually (W.isOpen.eventually_mem hw)]
    with y hy hU
  obtain ⟨m,he⟩ := eq ⟨y.val,hy⟩
  rw [← ev_eq]
  change res A y.val (germ A.ring.obj U y.val hU s) = _
  rw [he,res_proj]
  rfl

lemma contValue (s : Scalars A.ring U) : Continuous (sectionValue A s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨k,e,hx⟩ := A.cover x.val
  let y : e.domain := ⟨x.val,hx⟩
  obtain ⟨f,df,_,he⟩ := localRep e y x.property s
  rw [ContinuousAt, he.self_of_nhds x.property]
  have t := (df.continuousAt.tendsto.comp (e.embedding.continuous.tendsto y))
  rw [tendsto_def]
  intro V hv
  obtain ⟨W,hw,m⟩ := mem_nhds_iff.mp (inter_mem he (t hv)) |>.imp fun _ h => h
  exact mem_of_superset ((continuous_subtype_val.tendsto x)
    ((e.domain.isOpen.isOpenMap_subtype_val _ m.1).mem_nhds (mem_image_of_mem _ m.2))) (by
      rintro z ⟨w,hw',h⟩
      obtain ⟨h₁,h₂⟩ := hw hw'
      have hz : w.val ∈ U := h.symm ▸ z.property
      have eq : z = ⟨w.val,hz⟩ := Subtype.ext h.symm
      change sectionValue A s z ∈ V
      rw [eq,h₁ hz]
      exact h₂)

abbrev gev (A : ComplexSpace X) (x : X) := ev A (U := ⊤) ⟨x,trivial⟩

lemma gev_eq (b : GlobalHolomorphic A) (x : X) : gev A x b = globalValue A b x :=
  ev_eq b ⟨x,trivial⟩

lemma interpolate (h : IsStein A) (x : Fin m → X) (hx : Function.Injective x)
    (v : Cn m) : ∃ b : GlobalHolomorphic A, ∀ i, gev A (x i) b = v i := by
  have delta (i : Fin m) (s : Finset (Fin m)) (hi : i ∉ s) :
      ∃ b : GlobalHolomorphic A, gev A (x i) b = v i ∧ ∀ j ∈ s, gev A (x j) b = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨A.scalar ⊤ (v i),evalScalar A _ _,by simp⟩
    | @insert j s hj ih =>
      simp only [Finset.mem_insert,not_or] at hi
      obtain ⟨ij,his⟩ := hi
      obtain ⟨b,hb,hs⟩ := ih his
      obtain ⟨a,ha⟩ := h.2.2.2.1 _ _ (hx.ne ij)
      rw [← gev_eq,← gev_eq] at ha
      refine ⟨b * (a - A.scalar ⊤ (gev A (x j) a)) *
        A.scalar ⊤ (gev A (x i) a - gev A (x j) a)⁻¹,?_,?_⟩
      · simp only [map_mul,map_sub,hb,gev,evalScalar]
        rw [mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr ha),mul_one]
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simp [gev,evalScalar]
      · simp [hs l hl]
  choose b hb hz using fun i => delta i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  refine ⟨∑ i, b i,fun i => ?_⟩
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),hb]
  exact fun j _ hji => hz j i (Finset.mem_erase.mpr ⟨hji.symm,Finset.mem_univ _⟩)

open SectionTopology
abbrev O (A : ComplexSpace X) := SheafOfModules.unit A.ring

lemma patchCont (P : Patch A (O A)) :
    letI : TopologicalSpace (Scalars A.ring P.W) := P.space
    Continuous fun s : Scalars A.ring P.W =>
      (⟨sectionValue A s,contValue s⟩ : C(↥P.W,ℂ)) := by
  apply continuous_coinduced_dom.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  let p : P.W → P.D := fun x => ⟨P.e.coord ⟨x.val,P.sub x.property⟩,
    (P.cut ⟨x.val,P.sub x.property⟩).mp x.property⟩
  have cp : Continuous p := (P.e.embedding.continuous.comp
    (continuous_inclusion P.sub)).subtype_mk _
  have q (a : Coeff P.D) (x : P.W) : ev A x (P.q a) = a.val (p x) := by
    obtain ⟨g,hg,eq⟩ := a.property
    change res A _ (germ A.ring.obj P.W x.val x.property (P.q a)) = _
    rw [P.germs a g hg eq x,res_proj (A := A) P.e ⟨x.val,P.sub x.property⟩,← eq]
    rfl
  let _ : LocallyCompactSpace P.D := P.D.isOpen.locallyCompactSpace
  let row : Fin P.rank → Scalars A.ring P.W := fun i => P.row i
  let f := fun z : (Fin P.rank → Coeff P.D) × P.W =>
    ∑ i, (z.1 i).val (p z.2) * sectionValue A (P.row i) z.2
  have cf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).eval
      (cp.comp continuous_snd)).mul ((contValue _).comp continuous_snd)
  apply cf.congr
  intro z
  change f z = sectionValue A (∑ i, P.q (z.1 i) * row i) z.2
  simp only [f,row,← ev_eq,map_sum,map_mul,q]

abbrev canon (A : ComplexSpace X) : TopologicalSpace (GlobalHolomorphic A) :=
  canonical A (O A) ⊤

lemma joint (chart : chartType) (coh : coherent (O A)) :
    letI := canon A
    Continuous fun z : GlobalHolomorphic A × X => gev A z.2 z.1 := by
  let _ := canon A
  let _ := A.hausdorff
  let _ := compactCharts A
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨P,hp⟩ := (chart A _ coh).1 ⊤ ⟨z.2,trivial⟩
  have c : Continuous fun b : GlobalHolomorphic A =>
      (⟨sectionValue A (restrict (O A) P.property b),contValue _⟩ : C(↥P.val.W,ℂ)) := by
    apply continuous_iInf_dom (i := P) (t₁ := test A (O A) ⊤)
    let _ : TopologicalSpace (Sections (O A) ⊤) := test A (O A) ⊤ P
    let _ : TopologicalSpace (Sections (O A) P.val.W) := P.val.space
    let _ : TopologicalSpace (Scalars A.ring P.val.W) := P.val.space
    let _ : TopologicalSpace (GlobalHolomorphic A) := test A (O A) ⊤ P
    have cr : Continuous (fun b : GlobalHolomorphic A => (show Scalars A.ring P.val.W from restrict (O A) P.property b)) := continuous_induced_dom (t := P.val.space) (f := restrict (O A) P.property)
    exact (patchCont P.val).comp cr
  let _ : LocallyCompactSpace P.val.W := P.val.W.isOpen.locallyCompactSpace
  let i : GlobalHolomorphic A × P.val.W → GlobalHolomorphic A × X :=
    Prod.map id Subtype.val
  have hi : IsOpenMap i := IsOpenMap.id.prodMap P.val.W.isOpen.isOpenMap_subtype_val
  have cc : Continuous fun w : GlobalHolomorphic A × P.val.W => gev A w.2.val w.1 := by
    apply ((c.comp continuous_fst).eval continuous_snd).congr
    intro w
    change sectionValue A (restrict (O A) P.property w.1) w.2 = _
    rw [← ev_eq]
    exact congrArg (res A w.2.val) (germ_res_apply A.ring.obj (homOfLE P.property) _ _ w.1)
  let w : GlobalHolomorphic A × P.val.W := (z.1,⟨z.2,hp⟩)
  have ci : Continuous i := continuous_id.prodMap continuous_subtype_val
  change Tendsto _ (𝓝 (i w)) _
  rw [← hi.map_nhds_eq (ci.continuousAt),tendsto_map'_iff]
  exact cc.tendsto w

lemma glue {I Z R : Type} (p : I → Z → R → Prop)
    [TopologicalSpace I] (S : Set Y) (f : Y → R)
    (h : ∀ y ∈ S, ∃ W ∈ 𝓝 y, ∀ᶠ b in residual I, ∀ v : Z,
      {x | x ∈ f '' (S ∩ W) ∧ p b v x}.Countable) :
    ∀ᶠ b in residual I, ∀ v : Z,
      {x | x ∈ f '' S ∧ p b v x}.Countable := by
  choose W hw hp using h
  obtain ⟨t,ct,ht⟩ := (HereditarilyLindelofSpace.isLindelof S).elim_nhds_subcover' W hw
  have H := (eventually_countable_ball ct).2 (fun i _ => hp i.val i.property)
  filter_upwards [H] with b hb v
  apply (ct.biUnion (fun i hi => hb i hi v)).mono
  rintro _ ⟨⟨y,hy,rfl⟩,h⟩
  obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (ht hy)
  exact mem_iUnion₂.mpr ⟨i,hi,⟨y,⟨hy,hyi⟩,rfl⟩,h⟩

section
local instance topo (A : ComplexSpace X) : TopologicalSpace (GlobalHolomorphic A) := canon A
local instance scal (A : ComplexSpace X) : Module ℂ (GlobalHolomorphic A) :=
  Module.compHom _ (A.scalar ⊤)

def lin (A : ComplexSpace X) (x : X) : GlobalHolomorphic A →ₗ[ℂ] ℂ where
  toFun := gev A x
  map_add' := map_add _
  map_smul' c b := by
    change gev A x (A.scalar ⊤ c * b) = c * gev A x b
    rw [map_mul,gev,evalScalar]

lemma baire (A : ComplexSpace X) [IsTopologicalAddGroup (GlobalHolomorphic A)]
    [FirstCountableTopology (GlobalHolomorphic A)]
    (hc : @CompleteSpace (GlobalHolomorphic A) (IsTopologicalAddGroup.rightUniformSpace _)) :
    BaireSpace (GlobalHolomorphic A) := by
  let _ := IsTopologicalAddGroup.rightUniformSpace (GlobalHolomorphic A)
  let _ : IsUniformAddGroup (GlobalHolomorphic A) := isUniformAddGroup_of_addCommGroup
  let _ := IsUniformAddGroup.uniformity_countably_generated (α := GlobalHolomorphic A)
  let _ := UniformSpace.pseudoMetricSpace (GlobalHolomorphic A)
  infer_instance

variable (A) (H : Fin m → Scalars A.ring U) (a : Scalars A.ring U)

def tuple (x : U) : Cn m := fun i => sectionValue A (H i) x

/-- Local constancy on the whole level near a point in the open domain. -/
def flat (b : GlobalHolomorphic A) (v : Cn m) (x : U) : Prop :=
  tuple A H x = v ∧ ∃ c : ℂ, ∀ᶠ y in 𝓝 x, tuple A H y = v →
    sectionValue A a y + gev A y.val b = c

/-- One residual set works simultaneously for all levels. -/
def good (S : Set U) : Prop :=
  ∀ᶠ b in residual (GlobalHolomorphic A), ∀ v,
    {x | x ∈ S ∧ flat A H a b v x}.Countable

variable {A}
variable [IsTopologicalAddGroup (GlobalHolomorphic A)] [ContinuousSMul ℂ (GlobalHolomorphic A)]
  (hs : IsStein A) (jc : Continuous fun z : GlobalHolomorphic A × X => gev A z.2 z.1)

include hs jc in
lemma pieceGood (V : Set (Cn d)) (o : IsOpen V) (u : Cn d → U) (cu : ContinuousOn u V)
    (iu : InjOn u V) (du : ∀ s : Scalars A.ring U,
      DifferentiableOn ℂ (sectionValue A s ∘ u) V)
    (f : Cn d → Cn m) (df : HolomorphicMapOn f V)
    (eq : ∀ x ∈ V, tuple A H (u x) = f x)
    (rk : ∀ x ∈ V, Module.finrank ℂ (fderiv ℂ f x).range = r) :
    good A H a (u '' V) := by
  apply glue (flat A H a) V u
  intro x hx
  obtain ⟨p,q,W,ε,g,h,_,ow,xw,sub,_,dg,mf,mg,lf,lg,_,_,eh⟩ :=
    holomorphicConstantRank df hx (rk x hx) (fun y hy => (rk y hy).le)
  refine ⟨W,ow.mem_nhds xw,?_⟩
  let F := fun t => (p (f t),q t)
  let B := ball (p (f x)) ε
  let D := ball (q x) ε
  have gm : MapsTo g (B ×ˢ D) V := fun _ ht => sub (mg ht)
  cases subsingleton_or_nontrivial (Cn (d-r)) with
  | inl hsub =>
    apply Eventually.of_forall
    intro b v
    apply Set.Subsingleton.countable
    rintro _ ⟨⟨s,hs,rfl⟩,es,_⟩ _ ⟨⟨t,ht,rfl⟩,et,_⟩
    have e : F s = F t := Prod.ext
      (congrArg p (((eq _ hs.1).symm.trans es).trans (et.symm.trans (eq _ ht.1))))
      (Subsingleton.elim _ _)
    exact congrArg u (lf.injOn hs.2 ht.2 e)
  | inr hn =>
    let l := fun (y : Cn (d-r)) (z : Cn r) => u (g (z,y))
    have ds (y) (hy : y ∈ D) : DifferentiableOn ℂ (fun z => g (z,y)) B :=
      dg.comp (differentiableOn_id.prodMk (differentiableOn_const _)) (fun _ hz => ⟨hz,hy⟩)
    have ds' (y) (hy : y ∈ D) (s : Scalars A.ring U) :
        DifferentiableOn ℂ (fun z => sectionValue A s (l y z)) B :=
      (du s).comp (ds y hy) (fun _ hz => gm ⟨hz,hy⟩)
    have av : ∀ᶠ b in residual (GlobalHolomorphic A), ∀ z ∈ B, ∀ y ∈ D, ∀ c : ℂ,
        ¬ ∀ᶠ w in 𝓝 y, sectionValue A a (l w z) + gev A (l w z).val b = c := by
      apply productAvoid B D isOpen_ball isOpen_ball
        (fun y z => sectionValue A a (l y z)) (fun y z => lin A (l y z).val)
        (fun y hy => ds' y hy a)
      · intro y hy b
        apply (ds' y hy (A.ring.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op b)).congr
        intro z _
        rw [← ev_eq]
        exact (congrArg (res A (l y z).val)
          (germ_res_apply A.ring.obj (homOfLE (show U ≤ ⊤ from le_top)) _ _ b)).symm
      · intro y hy
        have cl : ContinuousOn (l y) B :=
          cu.comp (ds y hy).continuousOn (fun _ hz => gm ⟨hz,hy⟩)
        exact jc.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp (cl.domRestrict.comp continuous_snd)))
      · intro z hz w mw iw v
        apply interpolate hs (fun i => (l (w i) z).val) _ v
        intro i j hij
        have m (i) : (z,w i) ∈ B ×ˢ D := ⟨hz,mw (mem_univ i)⟩
        exact iw (congrArg Prod.snd (lg.injOn (m i) (m j)
          (iu (gm (m i)) (gm (m j)) (Subtype.ext hij))))
    filter_upwards [av] with b hb v
    apply Set.Subsingleton.countable
    rintro _ ⟨⟨s,sm,rfl⟩,es,c,hc⟩
    have m : F s ∈ B ×ˢ D := mf sm.2
    have cg : ContinuousAt g (F s) :=
      dg.continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds m)
    have t : Tendsto (fun w => g ((F s).1,w)) (𝓝 (F s).2) (𝓝 s) := by
      have t := cg.tendsto.comp (show Tendsto (fun w => ((F s).1,w)) (𝓝 (F s).2) (𝓝 (F s)) from tendsto_const_nhds.prodMk_nhds tendsto_id)
      rw [show g (F s) = s from lf sm.2] at t
      exact t
    have e : h (F s).1 = v := by
      rw [← eh _ m.1 _ m.2,show g (F s) = s from lf sm.2,← eq _ sm.1,es]
    exfalso
    apply hb _ m.1 _ m.2 c
    filter_upwards [isOpen_ball.eventually_mem m.2,
      ((cu.continuousAt (o.mem_nhds sm.1)).tendsto.comp t).eventually hc] with w hw he
    apply he
    exact (eq _ (gm (show ((F s).1,w) ∈ B ×ˢ D from ⟨m.1,hw⟩))).trans ((eh _ m.1 w hw).trans e)

omit [IsTopologicalAddGroup (GlobalHolomorphic A)] [ContinuousSMul ℂ (GlobalHolomorphic A)] in
lemma chartDiff (e : AnalyticChart A.toLocalComplexSheaf k)
    (V : Set (Cn d)) (o : IsOpen V) (g : Cn d → Cn k) (dg : DifferentiableOn ℂ g V)
    (j : Cn d → e.domain) (u : Cn d → U)
    (hj : ∀ t ∈ V, e.coord (j t) = g t) (hu : ∀ t ∈ V, (j t).val = (u t).val) :
    ContinuousOn u V ∧ ∀ s : Scalars A.ring U, DifferentiableOn ℂ (sectionValue A s ∘ u) V := by
  have tj (t) (ht : t ∈ V) : Tendsto j (𝓝 t) (𝓝 (j t)) := by
    rw [e.embedding.tendsto_nhds_iff,hj t ht]
    exact (dg.continuousOn.continuousAt (o.mem_nhds ht)).tendsto.congr'
      ((o.eventually_mem ht).mono fun z hz => (hj z hz).symm)
  constructor
  · intro t ht
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt,IsEmbedding.subtypeVal.tendsto_nhds_iff,← hu t ht]
    exact ((continuous_subtype_val.tendsto _).comp (tj t ht)).congr'
      ((o.eventually_mem ht).mono fun z hz => hu z hz)
  intro s t ht
  have hm : (j t).val ∈ U := (hu t ht).symm ▸ (u t).property
  obtain ⟨f,df,_,he⟩ := localRep e (j t) hm s
  rw [hj _ ht] at df
  have eq : sectionValue A s ∘ u =ᶠ[𝓝 t] f ∘ g := by
    filter_upwards [(tj t ht).eventually he,o.eventually_mem ht] with y hy h
    have hU : (j y).val ∈ U := (hu y h).symm ▸ (u y).property
    simpa only [Function.comp_apply,← hj y h,show u y = ⟨(j y).val,hU⟩ from
      Subtype.ext (hu y h).symm] using hy hU
  exact (eq.differentiableAt_iff.mpr (df.comp t (dg.differentiableAt
    (o.mem_nhds ht)))).differentiableWithinAt

omit [IsTopologicalAddGroup (GlobalHolomorphic A)] [ContinuousSMul ℂ (GlobalHolomorphic A)] in
lemma chartData (e : AnalyticChart A.toLocalComplexSheaf k) (x : e.domain)
    (hx : x.val ∈ U) :
    ∃ (W : Set (Cn k)) (f : Cn k → Cn m), e.coord x ∈ W ∧ W ⊆ e.ambient ∧
      HolomorphicMapOn f W ∧ ∀ y : e.domain, e.coord y ∈ W →
        ∃ hy : y.val ∈ U, tuple A H ⟨y.val,hy⟩ = f (e.coord y) := by
  choose F _ df eq using fun i => localRep e x hx (H i)
  have h : ∀ᶠ y in 𝓝 x, ∃ hy : y.val ∈ U, tuple A H ⟨y.val,hy⟩ = fun i => F i (e.coord y) := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (U.isOpen.eventually_mem hx),
      eventually_all.mpr eq] with y hy he
    exact ⟨hy,funext fun i => he i hy⟩
  rw [e.embedding.isInducing.nhds_eq_comap,eventually_comap] at h
  obtain ⟨W,sub,o,hw⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (e.ambient.isOpen.mem_nhds (e.inside x)) (inter_mem (eventually_all.mpr df) h))
  refine ⟨W,fun z i => F i z,hw,fun _ m => (sub m).1,⟨o,fun i =>
    (holomorphicIff o).mpr fun z hz => ((sub hz).2.1 i).differentiableWithinAt⟩,?_⟩
  exact fun y hy => (sub hy).2.2 y rfl

def liftSet (U : Opens X) (e : AnalyticChart A.toLocalComplexSheaf k)
    (P : Set (Cn k)) : Set U :=
  {y | ∃ h : y.val ∈ e.domain, e.coord ⟨y.val,h⟩ ∈ P}

include hs jc in
lemma globalGood (rp : Expected.rankPieces) : good A H a univ := by
  classical
  let _ := hs.1
  rw [← image_id (univ : Set U)]
  apply glue (flat A H a)
  intro x _
  obtain ⟨k,e,hx⟩ := A.cover x.val
  let y : e.domain := ⟨x.val,hx⟩
  obtain ⟨W,f,hw,sub,hf,eq⟩ := chartData H e y x.property
  let R : RankTests k := ⟨1,fun _ => m,fun _ => f,0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i⟩
  have an : IsAnalyticSubset W (W ∩ range e.coord) := by
    refine ⟨hf.1,inter_subset_left,fun z hz => ⟨W,hf.1,hz,Subset.rfl,e.count,e.eqn,
      fun i => (holomorphicIff hf.1).mpr ((powerDifferentiable (e.holo i)).mono sub),?_⟩⟩
    intro t ht
    rw [e.image]
    exact ⟨fun h => h.2.2,fun h => ⟨ht,sub ht,h⟩⟩
  obtain ⟨C,ct,cover,pieces⟩ := rp R an ⟨fun _ => hf,fun i => Fin.elim0 i⟩
  have goodP (P) (hP : P ∈ C) : good A H a (liftSet U e P) := by
    have sp : P ⊆ W ∩ range e.coord := cover ▸ subset_sUnion_of_mem hP
    obtain ⟨_,d,V,g,_,p,hg,im,_,_,left,rank,_⟩ := pieces P hP
    have gm : MapsTo g V P := fun t ht => im ▸ mem_image_of_mem g ht
    let _ : Nonempty e.domain := ⟨y⟩
    let _ : Nonempty U := ⟨x⟩
    have ex (t) (ht : t ∈ V) : ∃ j : e.domain, ∃ u : U, e.coord j = g t ∧
        j.val = u.val ∧ tuple A H u = f (g t) := by
      obtain ⟨j,hj⟩ := (sp (gm ht)).2
      obtain ⟨m,hm⟩ := eq j (hj.symm ▸ (sp (gm ht)).1)
      exact ⟨j,⟨j.val,m⟩,hj,rfl,hm.trans (congrArg f hj)⟩
    choose! j u hj hu he using ex
    have dg := (holomorphicMapIff hg.1).mp hg
    obtain ⟨cu,du⟩ := chartDiff e V hg.1 g dg j u hj hu
    have iu : InjOn u V := by
      intro t ht s hs h
      have ej : j t = j s := Subtype.ext ((hu t ht).trans
        ((congrArg Subtype.val h).trans (hu s hs).symm))
      apply left.injOn ht hs
      rw [← hj t ht,← hj s hs,ej]
    have df : HolomorphicMapOn (f ∘ g) V := (holomorphicMapIff hg.1).mpr
      (((holomorphicMapIff hf.1).mp hf).comp dg (fun _ ht => (sp (gm ht)).1))
    obtain ⟨r,hr⟩ := rank 0
    have hgood := pieceGood H a hs jc V hg.1 u cu iu du (f ∘ g) df he (r := r) hr
    apply Eventually.mono hgood
    intro b hb v
    apply (hb v).mono
    rintro z ⟨⟨hz,h⟩,fz⟩
    rw [← im] at h
    obtain ⟨t,ht,et⟩ := h
    have ej : j t = ⟨z.val,hz⟩ := e.embedding.injective ((hj t ht).trans et)
    exact ⟨⟨t,ht,Subtype.ext ((hu t ht).symm.trans (congrArg Subtype.val ej))⟩,fz⟩
  refine ⟨liftSet U e W,?_,?_⟩
  · have m := e.domain.isOpen.isOpenMap_subtype_val.image_mem_nhds
      ((e.embedding.continuous.tendsto y) (hf.1.mem_nhds hw))
    apply mem_of_superset ((continuous_subtype_val.continuousAt (x := x)).preimage_mem_nhds m)
    rintro z ⟨t,ht,he⟩
    have hm : z.val ∈ e.domain := he ▸ t.property
    exact ⟨hm,by rwa [show (⟨z.val,hm⟩ : e.domain) = t from Subtype.ext he.symm]⟩
  have h := (eventually_countable_ball ct).mpr (fun P hP => show
      ∀ᶠ b in residual (GlobalHolomorphic A), ∀ v,
        {z | z ∈ liftSet U e P ∧ flat A H a b v z}.Countable from goodP P hP)
  filter_upwards [h] with b hb v
  apply (ct.biUnion (fun P hp => hb P hp v)).mono
  rintro _ ⟨⟨z,⟨_,hz,hw⟩,rfl⟩,fz⟩
  have m : e.coord ⟨z.val,hz⟩ ∈ ⋃₀ C := by rw [cover]; exact ⟨hw,mem_range_self _⟩
  obtain ⟨P,hp,hzP⟩ := m
  exact mem_iUnion₂.mpr ⟨P,hp,⟨hz,hzP⟩,fz⟩

open Drop
lemma moved {a b : Cn k} (e : Cn k ≃ Cn k) (de : Differentiable ℂ e) (he : e b = a)
    (di : Differentiable ℂ e.symm) {F S : AnalyticSetGerm a} (br : GermBranch F S) :
    GermBranch (changeGerm e de he F) (changeGerm e de he S) := by
  refine ⟨changeIrred e de he di br.1,changeMono e de he br.2.1,?_⟩
  intro T ht le ge
  let hi := e.symm_apply_eq.mpr he.symm
  have m := changeMono e.symm di hi
  have h := br.2.2 _ (changeIrred e.symm di hi de ht)
    (by simpa only [changeBack e de he di] using m le)
    (by simpa only [changeBack e de he di] using m ge)
  rw [← h]
  exact (changeBack e.symm di hi de T).symm

/-- Isolate a smooth patch of the chosen branch using the finite decomposition. -/
lemma originPatch (bp : Expected.branchRankPatch) {F S : OriginGerm k}
    {Y Z : Set (Cn k)} (rY : RepresentsGerm F Y) (rZ : RepresentsGerm S Z)
    (br : GermBranch F S) (hd : GermDimension S d) (pos : 0 < d) :
    ∃ W : Set (Cn k), IsOpen W ∧ (W ∩ Z).Nonempty ∧ W ∩ Z ⊆ Y ∧ W ∩ Y ⊆ Z ∧
      ∀ x ∈ W ∩ Z, ReducedRegularAt Z x d := by
  classical
  let C := {T | GermBranch F T}
  have dec : BranchDecomposition F C := (uniqueBranches F).1
  choose U T _ _ hT using fun G : OriginGerm k => G.property
  have eq := (GermGeometry.lub_iff_union dec.1 T (fun G _ => hT G)).mp dec.2.1
  have ey : ∀ᶠ y in 𝓝 (0 : Cn k), y ∈ Y → y ∈ ⋃ G ∈ C, T G :=
    (Germ.coe_eq.mp (rY.trans eq.symm)).mono fun _ h => fun hy => Eq.mp h hy
  have ez : ∀ᶠ y in 𝓝 (0 : Cn k), y ∈ T S → y ∈ Z :=
    (Germ.coe_eq.mp ((hT S).trans rZ.symm)).mono fun _ h => fun hy => Eq.mp h hy
  let B := T '' (C \ {S})
  have other : ∀ V ∈ B, ∃ G, RepresentsGerm G V ∧ GermBranch F G ∧ G ≠ S := by
    rintro _ ⟨G,h,rfl⟩
    exact ⟨G,hT G,h.1,h.2⟩
  obtain ⟨_,_,W,o,sub,ne,inc,dis,reg⟩ :=
    bp F S Y Z rY rZ br hd pos B ((dec.1.sdiff).image T) other {univ}
      (countable_singleton _) (by simp) (by simp [isOpen_univ.isLocallyClosed])
      _ (inter_mem ey ez)
  refine ⟨W,o,ne,fun _ h => (inc h).2,?_,reg⟩
  intro y hy
  obtain ⟨G,hG,m⟩ := mem_iUnion₂.mp ((sub hy.1).1 hy.2)
  by_cases h : G = S
  · exact (sub hy.1).2 (h ▸ m)
  exact (Set.disjoint_left.mp dis hy.1 (mem_sUnion.mpr ⟨T G,⟨G,⟨hG,h⟩,rfl⟩,m⟩)).elim

lemma largePatch {W Z : Set (Cn k)} (o : IsOpen W) {x : Cn k} (hx : x ∈ W)
    (reg : ReducedRegularAt Z x d) (pos : 0 < d) : ¬ (W ∩ Z).Countable := by
  intro count
  let _ : NeZero d := ⟨pos.ne'⟩
  obtain ⟨hz,U,V,f,g,xu,_,hg,mf,mg,lf,lg⟩ := reg
  have m := mf (show x ∈ U ∩ Z from ⟨xu,hz⟩)
  have t : Tendsto g (𝓝 (f x)) (𝓝 x) := by
    have c := ((holomorphicMapIff hg.1).mp hg).continuousOn.continuousAt (hg.1.mem_nhds m)
    simpa only [lf (show x ∈ U ∩ Z from ⟨xu,hz⟩)] using c.tendsto
  have h : f '' (W ∩ Z) ∈ 𝓝 (f x) := by
    filter_upwards [t.eventually (o.eventually_mem hx),hg.1.eventually_mem m] with y hy hv
    exact ⟨g y,⟨hy,(mg hv).2⟩,lg hv⟩
  exact (volume.measure_pos_of_mem_nhds h).ne' ((count.image f).measure_zero volume)

lemma branchLarge (bp : Expected.branchRankPatch) {a : Cn k} {F S : AnalyticSetGerm a}
    {Y Z : Set (Cn k)} (rY : RepresentsGerm F Y) (rZ : RepresentsGerm S Z)
    (br : GermBranch F S) (hd : GermDimension S d) (pos : 0 < d) :
    ¬ {y | y ∈ Y ∧ ∀ᶠ z in 𝓝 y, z ∈ Y → z ∈ Z}.Countable := by
  intro count
  let e := Equiv.addRight a
  have de : Differentiable ℂ e := differentiable_id.add (differentiable_const a)
  have di : Differentiable ℂ e.symm := differentiable_id.sub (differentiable_const a)
  have he : e 0 = a := zero_add a
  have re (G : AnalyticSetGerm a) (T : Set (Cn k)) (rt : RepresentsGerm G T) :
      RepresentsGerm (changeGerm e de he G) (e ⁻¹' T) := by
    unfold RepresentsGerm at rt
    unfold RepresentsGerm changeGerm
    simp only [← rt]
    rfl
  obtain ⟨W,o,⟨x,hx⟩,sub,inc,reg⟩ := originPatch bp (re F Y rY) (re S Z rZ)
    (moved e de he di br) (changeDimension e de he di hd) pos
  apply largePatch o hx.1 (reg x hx) pos
  apply (count.image e.symm).mono
  intro y hy
  refine ⟨e y,⟨sub hy,?_⟩,e.symm_apply_apply y⟩
  have m : e.symm (e y) ∈ W := by simpa using hy.1
  filter_upwards [(di.continuous.tendsto _).eventually (o.eventually_mem m)] with z hz h
  have hz' : e.symm z ∈ e ⁻¹' Y := by simpa using h
  simpa using (show e (e.symm z) ∈ Z from inc ⟨hz,hz'⟩)

omit [IsTopologicalAddGroup (GlobalHolomorphic A)] [ContinuousSMul ℂ (GlobalHolomorphic A)] in
lemma ofCount (bp : Expected.branchRankPatch) (b : GlobalHolomorphic A)
    (hb : ∀ v, {x | x ∈ (univ : Set U) ∧ flat A H a b v x}.Countable) :
    CutsFibers A H a b := by
  intro v k e x hx hv F S rF br d hd pos Z rZ c
  by_contra! h
  apply branchLarge bp rF rZ br hd pos
  let D := {y : U | y ∈ (univ : Set U) ∧ flat A H a b v y}
  have count : {y : e.domain | y.val ∈ Subtype.val '' D}.Countable :=
    ((hb v).image Subtype.val).preimage Subtype.val_injective
  apply (count.image e.coord).mono
  rintro _ ⟨⟨y,⟨hy,lev⟩,rfl⟩,he⟩
  refine ⟨y,⟨⟨y.val,hy⟩,⟨mem_univ _,funext lev,c,?_⟩,rfl⟩,rfl⟩
  have m := e.domain.isOpen.isOpenMap_subtype_val.image_mem_nhds
    ((e.embedding.continuous.tendsto y).eventually he)
  have t : ContinuousAt (Subtype.val : U → X) ⟨y.val,hy⟩ := continuous_subtype_val.continuousAt
  filter_upwards [t.preimage_mem_nhds m] with z hz hzv
  obtain ⟨w,hw,eq⟩ := hz
  have hu : w.val ∈ U := eq.symm ▸ z.property
  have ez : z = ⟨w.val,hu⟩ := Subtype.ext eq.symm
  subst z
  have wz := hw (show e.coord w ∈ chartLevel A H v e from ⟨w,⟨hu,congrFun hzv⟩,rfl⟩)
  rw [gev_eq]
  exact h w hu wz

theorem _root_.FourVolumes.AN05.cutFibers_conditional (rp : Expected.rankPieces) (bp : Expected.branchRankPatch)
    (chart : SectionTopology.chartType) (matching : SectionTopology.matchingType) : Expected.cutFibers := by
  intro X A n hs _ U m H a
  let _ := hs.1
  have coh : coherent (O A) := Oka.okaSpace A
  obtain ⟨hg,sm,_,_,fc,complete⟩ := (@matching X hs.1 A (O A) coh ⊤).1
  let _ : IsTopologicalAddGroup (GlobalHolomorphic A) := hg
  let _ : ContinuousSMul ℂ (GlobalHolomorphic A) := sm
  let _ : FirstCountableTopology (GlobalHolomorphic A) := fc
  let _ := baire A complete
  apply dense_of_mem_residual
  exact (globalGood H a hs (joint chart coh) rp).mono (fun b hb => ofCount H a bp b hb)
end
end FourVolumes.AN05.Cut

theorem _root_.«FourVolumes».«AN05».«cutFibers» : _root_.«FourVolumes».«AN05».«Expected».«cutFibers» :=
  @_root_.«FourVolumes».«AN05».«cutFibers_conditional» (@_root_.«FourVolumes».«AN05».«rankPieces») (@_root_.«FourVolumes».«AN05».«branchRankPatch») (@_root_.«FourVolumes».«AN05».«SectionTopology».«chart») (@_root_.«FourVolumes».«AN05».«SectionTopology».«matching»)
