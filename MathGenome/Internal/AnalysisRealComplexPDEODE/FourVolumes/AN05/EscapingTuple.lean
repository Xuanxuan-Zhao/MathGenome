import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_POLYHEDRON
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Topology.UniformSpace.CompactConvergence
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.EscapingTuple
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SectionTopology
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.DerivedSet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.DiscreteSubset
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D02_NULLSTELLENSATZ
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D03_REDUCTION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SectionTopology
noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter Topology TopCat.Presheaf Set
namespace FourVolumes.AN05.Escape
open SectionTopology Polyhedron
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{0}} {A : ComplexSpace X} {n : ℕ}
abbrev M (A : ComplexSpace X) := SheafOfModules.unit A.ring
abbrev T (A : ComplexSpace X) (U : Opens X) : TopologicalSpace (Scalars A.ring U) :=
  canonical A (M A) U
lemma compactLevel (f : X → Cn n) (cf : Continuous f)
    (h : ∀ (x : X) (R : ℝ), ∃ P : Set X, IsOpen P ∧ IsCompact (closure P) ∧
      x ∈ P ∧ ∀ y ∈ frontier P, R < ‖f y‖) (R : ℝ) (x : X) :
    IsCompact (connectedComponentIn {y | ‖f y‖ ≤ R} x) := by
  let S := {y | ‖f y‖ ≤ R}
  by_cases hx : x ∈ S
  · obtain ⟨P,o,c,m,b⟩ := h x R
    have cl : IsClosed S := isClosed_le cf.norm continuous_const
    have cc : IsClosed (connectedComponentIn S x) := by
      rw [connectedComponentIn_eq_image hx]
      exact cl.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    refine c.of_isClosed_subset cc ?_
    intro y hy
    by_contra hny
    have cov : connectedComponentIn S x ⊆ P ∪ (closure P)ᶜ := by
      intro z hz
      by_cases hp : z ∈ P
      · exact Or.inl hp
      exact Or.inr fun hh => (b z ⟨hh,fun hi => hp (interior_subset hi)⟩).not_ge
        (connectedComponentIn_subset S x hz)
    obtain ⟨z,_,hz,hn⟩ := isPreconnected_connectedComponentIn P _ o
      isClosed_closure.isOpen_compl cov ⟨x,mem_connectedComponentIn hx,m⟩ ⟨y,hy,hny⟩
    exact hn (subset_closure hz)
  · rw [connectedComponentIn_eq_empty hx]
    exact isCompact_empty

lemma tupleResidue (f : Fin n → GlobalHolomorphic A) (x : X) (v : Cn n) :
    HasTupleValue A f x v ↔ tupleValue A f x = v := by
  obtain ⟨w,hw,hc,hu⟩ := residue A x
  rw [funext_iff]
  apply forall_congr'
  intro j
  change (¬ IsUnit (globalGerm A (f j - A.scalar ⊤ (v j)) x)) ↔ globalValue A (f j) x = v j
  rw [← hu,hw]
  have eq : globalGerm A (f j - A.scalar ⊤ (v j)) x =
      globalGerm A (f j) x - globalGerm A (A.scalar ⊤ (v j)) x := map_sub _ _ _
  rw [eq,map_sub,hc,sub_eq_zero]

lemma fixedHull (st : IsStein A) {K : Set X} (hk : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ L = A.holomorphicHull L := by
  let L := A.holomorphicHull K
  have cl : IsCompact L := st.2.2.1 K hk
  have kl : K ⊆ L := fun x hx => ⟨⟨x,hx⟩,fun f =>
    le_csSup (hk.bddAbove_image (cont f).norm.continuousOn) (mem_image_of_mem _ hx)⟩
  have eq : L = A.holomorphicHull L := by
    apply Subset.antisymm
    · exact fun x hx => ⟨⟨x,hx⟩,fun f =>
        le_csSup (cl.bddAbove_image (cont f).norm.continuousOn) (mem_image_of_mem _ hx)⟩
    intro x hx
    obtain ⟨y,hy⟩ := hx.1
    refine ⟨hy.1,fun f => (hx.2 f).trans (csSup_le ⟨_,mem_image_of_mem _ hy⟩ ?_)⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2 f
  exact ⟨L,cl,kl,eq⟩

lemma enclose (red : Expected.polyhedralReduction.{0}) (st : IsStein A)
    (hn : 1 ≤ n) (hd : DimensionLE A n) {K : Set X} (hk : IsCompact K) :
    ∃ (P : Set X) (g : Fin n → GlobalHolomorphic A), K ⊆ P ∧ IsFrame A P g := by
  obtain ⟨L,cl,kl,eq⟩ := fixedHull st hk
  obtain ⟨V,W,k,F,_,o,l,w,c,_,e,_⟩ := polyhedron A st L univ cl eq isOpen_univ (subset_univ _)
  have t : Continuous (tupleValue A F) := continuous_pi fun i => cont (F i)
  have a (y) (hy : y ∈ W) : ‖tupleValue A F y‖ < 1 :=
    (pi_norm_lt_iff one_pos).2 ((show y ∈ {x | x ∈ V ∧ ∀ j, ‖tupleValue A F x j‖ < 1}
      from e ▸ hy).2)
  have fr : IsFramed A W := by
    refine ⟨k,F,o,c.of_isClosed_subset isClosed_closure (w.trans subset_closure),
      fun y hy => ⟨_,(tupleResidue F y _).2 rfl,a y hy⟩,fun y hy =>
      ⟨_,(tupleResidue F y _).2 rfl,le_antisymm ?_ ?_⟩⟩
    · exact closure_minimal (fun z hz => (a z hz).le)
        (isClosed_le t.norm continuous_const) hy.1
    · by_contra! h
      apply hy.2
      rw [o.interior_eq,e]
      exact ⟨w hy.1,(pi_norm_lt_iff one_pos).1 h⟩
  obtain ⟨P,g,h,_,r⟩ := red A hn hd hk (kl.trans l) fr
  exact ⟨P,g,h,r⟩
lemma glue (R : Rings X) (W : Opens X) (g : ∀ x : W, analyticStalk R x.val)
    (h : ∀ x : W, ∃ (V : Opens X) (s : Scalars R V), x.val ∈ V ∧
      ∀ y : W, ∀ hy : y.val ∈ V, germ R.obj V y.val hy s = g y) :
    ∃ s : Scalars R W, ∀ y : W, germ R.obj W y.val y.property s = g y := by
  choose V s m e using h
  let U := fun x => V x ⊓ W
  let t := fun x => R.obj.map (homOfLE (show U x ≤ V x from inf_le_left)).op (s x)
  have a (x : W) (z : X) (hz : z ∈ U x) :
      germ R.obj (U x) z hz (t x) = g ⟨z,hz.2⟩ := by
    unfold t
    rw [germ_res_apply]
    exact e x ⟨z,hz.2⟩ hz.1
  have c : IsCompatible R.obj U t := by
    intro i j
    apply section_ext R
    intro z hz
    rw [germ_res_apply]
    exact (a i z hz.1).trans ((a j z hz.2).symm.trans (germ_res_apply R.obj _ z hz (t j)).symm)
  obtain ⟨r,hr,_⟩ := TopCat.Sheaf.existsUnique_gluing R U t c
  have l : W ≤ ⨆ x, U x := fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,m ⟨z,hz⟩,hz⟩
  refine ⟨R.obj.map (homOfLE l).op r,fun y => ?_⟩
  have b := a y y.val ⟨m y,y.property⟩
  rw [← hr y,germ_res_apply] at b
  rw [germ_res_apply]
  exact b

/-- Use the unit section as a single generator. Gluing the projected ambient germs
constructs the quotient map on the chosen disk, including all nilpotent data. -/
lemma makePatch (e : AnalyticChart A.toLocalComplexSheaf n)
    (D : Opens (Cn n)) (disk : ∃ a r, (D : Set (Cn n)) = polydisc a r)
    (inside : D ≤ e.ambient) (f : Cn n → ℂ) (hf : HolomorphicOn f D)
    (small : ∀ z ∈ D, ‖f z‖ < 1) (s : GlobalHolomorphic A)
    (eq : ∀ z : e.domain, ∀ h : e.coord z ∈ D,
      globalGerm A s z.val = e.proj z (ambientGerm f D.isOpen hf _ h)) :
    ∃ P : Patch A (M A), (P.W : Set X) = Subtype.val '' (e.coord ⁻¹' (D : Set (Cn n))) ∧
      (∃ i, ∀ a, P.lift a = P.q (a i)) ∧
      ∃ b : Coeff P.D, (∀ z, ‖b.val z‖ < 1) ∧
        P.q b = A.ring.obj.map (homOfLE (show P.W ≤ ⊤ from le_top)).op s := by
  let W : Opens X := ⟨_, e.domain.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    (D.isOpen.preimage e.embedding.continuous)⟩
  have sub : W ≤ e.domain := fun _ ⟨z,_,hz⟩ => hz ▸ z.property
  have cut (z : e.domain) : z.val ∈ W ↔ e.coord z ∈ D := by
    exact Subtype.val_injective.mem_set_image
  have lift (b : Coeff D) : ∃ s : Scalars A.ring W,
      ∀ (g : Cn n → ℂ) (hg : HolomorphicOn g D), (∀ z : D, g z.val = b.val z) →
      ∀ x : W, germ A.ring.obj W x.val x.property s =
        e.proj ⟨x.val,sub x.property⟩ (ambientGerm g D.isOpen hg _
          ((cut ⟨x.val,sub x.property⟩).mp x.property)) := by
    obtain ⟨f,hf,ef⟩ := b.property
    let p := fun x : W => (⟨x.val,sub x.property⟩ : e.domain)
    have k (x : W) := (cut (p x)).mp x.property
    obtain ⟨s,hs⟩ := glue A.ring W
      (fun x => e.proj (p x) (ambientGerm f D.isOpen hf _ (k x))) (by
        intro x
        obtain ⟨V,l,t,m,r⟩ := e.sections D f hf (p x) (k x)
        exact ⟨V,t,m,fun y hy => (r ⟨y.val,hy⟩).choose_spec⟩)
    refine ⟨s,fun g hg eg x => (hs x).trans (congrArg (e.proj (p x)) (Subtype.ext ?_))⟩
    apply Germ.coe_eq.mpr
    filter_upwards [D.isOpen.mem_nhds (k x)] with z hz
    exact (ef ⟨z,hz⟩).trans (eg ⟨z,hz⟩).symm
  choose q hq using lift
  have gen : generates (M A) (fun _ : Fin 1 => (1 : Scalars A.ring W)) := by
    intro V h t y hy
    refine ⟨V,le_rfl,hy,fun _ => t,?_⟩
    let a : Scalars A.ring V := t
    change (∑ _ : Fin 1, a * A.ring.obj.map (homOfLE h).op 1) =
      A.ring.obj.map (𝟙 (op V)) a
    simp
  let P : Patch A (M A) := ⟨n,e,D,disk,inside,W,sub,cut,q,hq,1,fun _ => (1 : Scalars A.ring W),gen⟩
  let b : Coeff D := ⟨⟨_,(powerDifferentiable hf).continuousOn.domRestrict⟩,f,hf,fun _ => rfl⟩
  refine ⟨P,rfl,⟨(0 : Fin 1),fun a => ?_⟩,b,fun z => small _ z.property,?_⟩
  · change (∑ i : Fin 1, q (a i) * 1) = q (a 0)
    simp
  apply section_ext A.ring
  intro x hx
  rw [germ_res_apply]
  exact (hq b f hf (fun _ => rfl) ⟨x,hx⟩).trans (eq ⟨x,sub hx⟩ _).symm

def Simple (P : Patch A (M A)) : Prop :=
  ∃ i, ∀ a, P.lift a = P.q (a i)

def SmallLift (P : Patch A (M A)) (s : GlobalHolomorphic A) : Prop :=
  ∃ b : Coeff P.D, (∀ z, ‖b.val z‖ < 1) ∧
    P.q b = A.ring.obj.map (homOfLE (show P.W ≤ ⊤ from le_top)).op s

/-- On a patch admitting a lift of modulus less than one, the lifted powers converge
uniformly on compact subsets. Continuity of the quotient map gives section convergence. -/
lemma powers (P : Patch A (M A)) (hp : Simple P)
    (s : GlobalHolomorphic A) (h : SmallLift P s) :
    Tendsto (fun k : ℕ => restrict (M A) (show P.W ≤ ⊤ from le_top) (s ^ k))
      atTop (@nhds _ P.space 0) := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨b,hb,eb⟩ := h
  obtain ⟨f,hf,ef⟩ := b.property
  have hf' (k : ℕ) : HolomorphicOn (fun z => f z ^ k) P.D :=
    (holomorphicIff P.D.isOpen).2 ((powerDifferentiable hf).pow k)
  let B : ℕ → Coeff P.D := fun k => ⟨b.val ^ k,fun z => f z ^ k,hf' k,fun z => by
    change f z.val ^ k = b.val z ^ k
    rw [ef]⟩
  have h0 : HolomorphicOn (fun _ : Cn P.dim => (0 : ℂ)) P.D :=
    (holomorphicIff P.D.isOpen).2 (differentiableOn_const _)
  let Z : Coeff P.D := ⟨0,_,h0,fun _ => rfl⟩
  have lim : Tendsto B atTop (𝓝 Z) := by
    rw [IsEmbedding.subtypeVal.isInducing.nhds_eq_comap, tendsto_comap_iff,
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
    intro K hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    rcases K.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨z,hz,m⟩ := hK.exists_isMaxOn hn b.val.continuous.norm.continuousOn
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hb z)).eventually
      (gt_mem_nhds he)] with k hk y hy
    change dist (0 : ℂ) (b.val y ^ k) < ε
    rw [dist_zero_left,norm_pow]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) (m hy) k) hk
  have q0 : P.q Z = 0 := by
    apply section_ext A.ring
    intro x hx
    rw [P.germs Z _ h0 (fun _ => rfl) ⟨x,hx⟩,map_zero]
    exact map_zero (P.e.proj _)
  have qk (k : ℕ) : P.q (B k) = A.ring.obj.map (homOfLE
      (show P.W ≤ ⊤ from le_top)).op (s ^ k) := by
    rw [map_pow,← eb]
    apply section_ext A.ring
    intro x hx
    have e := P.germs (B k) _ (hf' k) (fun z => by
      change f z.val ^ k = b.val z ^ k
      rw [ef]) ⟨x,hx⟩
    rw [e,map_pow,P.germs b _ hf ef ⟨x,hx⟩,← map_pow]
    apply congrArg
    apply Subtype.ext
    exact (Germ.coe_pow f k)
  letI := P.space
  have ct : @Continuous _ _ inferInstance P.space P.lift := continuous_coinduced_rng
  have l : Tendsto (fun k : ℕ => fun _ : Fin P.rank => B k) atTop
      (𝓝 (fun _ => Z)) := tendsto_pi_nhds.mpr fun _ => lim
  have r := (ct.tendsto _).comp l
  simp only [Function.comp_def,hi,qk,q0] at r
  exact r

lemma localPatch (s : GlobalHolomorphic A) (U : Opens X) (x : X) (hx : x ∈ U)
    (hs : ‖globalValue A s x‖ < 1) :
    ∃ P : On A (M A) U, x ∈ P.val.W ∧ Simple P.val ∧ SmallLift P.val s := by
  let h := (A.cover x).choose_spec
  let e := h.choose
  let p : e.domain := ⟨x,h.choose_spec⟩
  obtain ⟨V,f,hf,W,l,_,hw,r⟩ := SpaceCharts.sectionExtension e p ⊤ (by trivial) s
  obtain ⟨hv,ev⟩ := r ⟨x,hw⟩
  have b : ‖f (e.coord p)‖ < 1 := by
    obtain ⟨v,_,he,_⟩ := (SpaceCharts.chartAlgebra e p).2
    have eq : globalValue A s x = v (globalGerm A s x) :=
      (he _).symm.trans (congrArg v (e.onto p (globalGerm A s x)).choose_spec)
    rw [eq] at hs
    change globalGerm A s x = e.proj p _ at ev
    rw [ev,he] at hs
    exact hs
  have a : Subtype.val ⁻¹' ((U ⊓ W : Opens X) : Set X) ∈ 𝓝 p :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds ((U ⊓ W).isOpen.mem_nhds ⟨hx,hw⟩)
  rw [e.embedding.isInducing.nhds_eq_comap] at a
  obtain ⟨L,hL,k⟩ := mem_comap.mp a
  have small := ((powerDifferentiable hf).continuousOn.continuousAt
    (V.isOpen.mem_nhds hv)).norm.eventually (gt_mem_nhds b)
  obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hL (e.ambient.isOpen.mem_nhds (e.inside p)))
      (inter_mem (V.isOpen.mem_nhds hv) small))
  let D : Opens (Cn _) := ⟨Metric.ball (e.coord p) ρ,Metric.isOpen_ball⟩
  have hd : HolomorphicOn f D := (holomorphicIff D.isOpen).2
    ((powerDifferentiable hf).mono fun _ hz => (sub hz).2.1)
  obtain ⟨P,ep,sp,bp⟩ := makePatch e D (by
    refine ⟨e.coord p,⟨fun _ => ρ,fun _ => hρ⟩,?_⟩
    ext z
    exact Metric.mem_ball.trans (by rw [dist_eq_norm]; exact pi_norm_lt_iff hρ))
    (fun _ hz => (sub hz).1.2) f hd (fun _ hz => (sub hz).2.2) s (by
      intro z hz
      exact (r ⟨z.val,(k (show z ∈ e.coord ⁻¹' L from (sub hz).1.1)).2⟩).choose_spec)
  have pu : P.W ≤ U := by
    intro y hy
    change y ∈ (P.W : Set X) at hy
    rw [ep] at hy
    obtain ⟨z,hz,rfl⟩ := hy
    exact (k (show z ∈ e.coord ⁻¹' L from (sub hz).1.1)).1
  refine ⟨⟨P,pu⟩,?_,sp,bp⟩
  change x ∈ (P.W : Set X)
  rw [ep]
  exact ⟨p,Metric.mem_ball_self hρ,rfl⟩

variable [SecondCountableTopology X]

lemma tests (mat : matchingType) (U : Opens X) (p : On A (M A) U → Prop)
    (h : ∀ x ∈ U, ∃ P : On A (M A) U, x ∈ P.val.W ∧ p P) :
    T A U = ⨅ P : {P // p P}, test A (M A) U P.val := by
  choose Q m b using fun x : U => h x.val x.property
  obtain ⟨I,c,e⟩ := isOpen_iUnion_countable (fun x : U => ((Q x).val.W : Set X))
    (fun x => (Q x).val.W.isOpen)
  have cov : Covers A (M A) U (Q '' I) := by
    intro y hy
    have a : y ∈ ⋃ i ∈ I, ((Q i).val.W : Set X) := by
      rw [e]
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,m ⟨y,hy⟩⟩
    obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp a
    exact ⟨Q i,mem_image_of_mem Q hi,hm⟩
  refine le_antisymm (le_iInf fun P => iInf_le _ P.val) ?_
  unfold T
  rw [(mat A _ (Oka.okaSpace A) U).2 _ (c.image Q) cov]
  apply le_iInf
  rintro ⟨_,i,_,rfl⟩
  exact iInf_le (fun P : {P // p P} => test A (M A) U P.val) ⟨Q i,b i⟩

lemma powerLimit (mat : matchingType) (U : Opens X) (s : GlobalHolomorphic A)
    (h : ∀ x ∈ U, ‖globalValue A s x‖ < 1) :
    Tendsto (fun k : ℕ => restrict (M A) (show U ≤ ⊤ from le_top) (s ^ k))
      atTop (@nhds _ (T A U) 0) := by
  rw [tests mat U (fun P : On A (M A) U => Simple P.val ∧ SmallLift P.val s)
    (fun x hx => localPatch s U x hx (h x hx)),nhds_iInf,tendsto_iInf]
  intro P
  letI := P.val.val.space
  unfold test
  rw [nhds_induced,tendsto_comap_iff, Operations.rz]
  simp only [Function.comp_def,Operations.rr]
  exact powers P.val.val P.property.1 s P.property.2

omit [SecondCountableTopology X] in
lemma joint (ch : chartType) (A : ComplexSpace X) :
    letI := T A ⊤
    Continuous (fun p : GlobalHolomorphic A × X => globalValue A p.1 p.2) := by
  letI := T A ⊤
  letI := A.hausdorff
  letI := SpaceCharts.compactCharts A
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,x⟩
  have z : ‖globalValue A 0 x‖ < 1 := by
    obtain ⟨w,hw,_⟩ := residue A x
    rw [hw]
    unfold globalGerm
    simp
  obtain ⟨Q,hx,⟨i,hi⟩,_⟩ := localPatch 0 ⊤ x trivial z
  let P := Q.val
  letI := P.space
  letI : LocallyCompactSpace P.W := P.W.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let y : P.W → P.e.domain := fun a => ⟨a.val,P.sub a.property⟩
  let d : P.W → P.D := fun a => ⟨P.e.coord (y a),(P.cut (y a)).mp a.property⟩
  letI : LocallyCompactSpace P.D := P.D.isOpen.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have cd : Continuous d := (P.e.embedding.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  choose w hw using fun a : P.W => (SpaceCharts.chartAlgebra P.e (y a)).2
  let E : Sections (M A) P.W × P.W → ℂ :=
    fun p => w p.2 (germ A.ring.obj P.W p.2.val p.2.property p.1)
  have ce : Continuous E := by
    have qt : IsQuotientMap P.lift := ⟨⟨rfl⟩,(ch A _ (Oka.okaSpace A)).2 P |>.1⟩
    apply qt.continuous_lift_prod_left
    have eq : (fun p : (Fin P.rank → Coeff P.D) × P.W => E (P.lift p.1,p.2)) =
        fun p => (p.1 i).val (d p.2) := by
      funext p
      obtain ⟨f,hf,ef⟩ := (p.1 i).property
      change w p.2 (germ A.ring.obj P.W p.2.val p.2.property (P.lift p.1)) = _
      rw [hi,P.germs _ _ hf ef, (hw p.2).2.1]
      exact ef (d p.2)
    rw [eq]
    exact continuous_eval.comp ((continuous_subtype_val.comp
      ((continuous_apply i).comp continuous_fst)).prodMk (cd.comp continuous_snd))
  have cr : Continuous (fun s : GlobalHolomorphic A => restrict (M A) Q.property s) :=
    continuous_iInf_dom (t₁ := test A (M A) ⊤) (i := Q) continuous_induced_dom
  have ct : Continuous (fun p : GlobalHolomorphic A × P.W => globalValue A p.1 p.2.val) := by
    convert ce.comp (cr.prodMap (continuous_id (X := P.W))) using 1
    funext p
    obtain ⟨g,hg⟩ := P.e.onto (y p.2) (globalGerm A p.1 p.2.val)
    refine (Polyhedron.value P.e (y p.2) p.1 g hg).trans ?_
    change _ = w p.2 (germ A.ring.obj P.W p.2.val p.2.property
      (A.ring.obj.map (homOfLE Q.property).op p.1))
    rw [germ_res_apply,← (hw p.2).2.1,hg]
    rfl
  have o := (IsOpenEmbedding.id (X := GlobalHolomorphic A)).prodMap
    P.W.isOpen.isOpenEmbedding_subtypeVal
  unfold ContinuousAt
  have he := o.map_nhds_eq (s,⟨x,hx⟩)
  change map _ _ = 𝓝 (s,x) at he
  rw [← he,tendsto_map'_iff]
  exact ct.tendsto _


/-- Only finitely many relatively compact patches are needed to test membership
in a given neighborhood. The compact set is independent of the power and multiplier. -/
lemma control (mat : matchingType) {N : Set (GlobalHolomorphic A)}
    (hn : N ∈ @nhds _ (T A ⊤) 0) :
    ∃ K : Set X, IsCompact K ∧ ∀ U : Opens X, K ⊆ U →
      ∀ s : GlobalHolomorphic A, (∀ x ∈ U, ‖globalValue A s x‖ < 1) →
      ∀ c : ℕ, ∀ᶠ k : ℕ in atTop, c • (s ^ k) ∈ N := by
  letI := A.hausdorff
  letI := SpaceCharts.compactCharts A
  let p := fun P : On A (M A) ⊤ => IsCompact (closure (P.val.W : Set X))
  have cover : ∀ x ∈ (⊤ : Opens X), ∃ P : On A (M A) ⊤, x ∈ P.val.W ∧ p P := by
    intro x _
    obtain ⟨K,hk,m⟩ := exists_compact_mem_nhds x
    have z : ‖globalValue A 0 x‖ < 1 := by
      obtain ⟨w,hw,_⟩ := residue A x
      rw [hw]
      unfold globalGerm
      simp
    obtain ⟨Q,hx,_⟩ := localPatch (A := A) 0 ⟨interior K,isOpen_interior⟩ x
      (mem_interior_iff_mem_nhds.mpr m) z
    exact ⟨⟨Q.val,le_top⟩,hx,hk.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ h => interior_subset (Q.property h)) hk.isClosed)⟩
  erw [tests mat ⊤ p cover,nhds_iInf] at hn
  obtain ⟨I,fi,V,hV,eq⟩ := Filter.mem_iInf.mp hn
  letI := fi.fintype
  refine ⟨⋃ i : I, closure (i.val.val.val.W : Set X),isCompact_iUnion (fun i => i.val.property),
    fun U l s hs c => ?_⟩
  letI := T A U
  obtain ⟨hg,_⟩ := (mat A _ (Oka.okaSpace A) U).1
  letI : IsTopologicalAddGroup (Scalars A.ring U) := hg
  let r := A.ring.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op
  have lim : Tendsto (fun k : ℕ => r (c • s ^ k)) atTop (𝓝 (0 : Scalars A.ring U)) := by
    have t : Tendsto (fun k : ℕ => r (s ^ k)) atTop (𝓝 (0 : Scalars A.ring U)) :=
      powerLimit mat U s hs
    simp only [map_nsmul]
    simpa using t.const_smul c
  rw [eq]
  simp only [mem_iInter, eventually_all]
  intro i
  let P := i.val.val.val
  have w : P.W ≤ U := fun y hy => l (mem_iUnion.mpr ⟨i,subset_closure hy⟩)
  letI := P.space
  have cr : Continuous (fun a : Scalars A.ring U => restrict (M A) w a) :=
    continuous_iInf_dom (t₁ := test A (M A) U) (i := ⟨P,w⟩) continuous_induced_dom
  have b := (cr.tendsto _).comp lim
  change Tendsto (fun k : ℕ => restrict (M A) w
    (restrict (M A) le_top (c • s ^ k))) atTop (𝓝 (restrict (M A) w 0)) at b
  simp only [Operations.rr,Operations.rz] at b
  have d : Tendsto (fun k : ℕ => c • s ^ k) atTop
      (@nhds _ (test A (M A) ⊤ i.val.val) 0) := by
    unfold test
    erw [nhds_induced,tendsto_comap_iff,Operations.rz]
    exact b
  exact d (hV i)

def Barrier (A : ComplexSpace X) (n : ℕ) (K : Set X) (R : ℝ) :
    Set (Fin n → GlobalHolomorphic A) :=
  {F | ∃ P : Set X, IsOpen P ∧ IsCompact (closure P) ∧ K ⊆ P ∧
    ∀ x ∈ frontier P, R < ‖tupleValue A F x‖}

omit [SecondCountableTopology X] in
lemma uniformOpen {Y : Type} [TopologicalSpace Y] (f : Y → X → ℝ)
    (ct : Continuous (fun z : Y × X => f z.1 z.2)) (K : Set X) (R : ℝ) :
    IsOpen {a | ∃ P : Set X, IsOpen P ∧ IsCompact (closure P) ∧ K ⊆ P ∧
      ∀ x ∈ frontier P, R < f a x} := by
  rw [isOpen_iff_mem_nhds]
  rintro F ⟨P,o,c,k,h⟩
  have cf := c.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have b := cf.eventually_forall_of_forall_eventually (x₀ := F)
    (P := fun G x => R < f G x)
    (fun x hx => (ct.tendsto (F,x)).eventually (lt_mem_nhds (h x hx)))
  exact Filter.mem_of_superset b fun G hG => ⟨P,o,c,k,hG⟩

omit [SecondCountableTopology X] in
lemma jointPi {Y : Type} [TopologicalSpace Y] (f : Y → X → ℂ)
    (ct : Continuous (fun z : Y × X => f z.1 z.2)) :
    Continuous (fun z : (Fin n → Y) × X => fun i => f (z.1 i) z.2) :=
  continuous_pi fun i => ct.comp (f := fun p : (Fin n → Y) × X => (p.1 i,p.2)) (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

omit [SecondCountableTopology X] in
lemma barrierOpen (ch : chartType) (K : Set X) (R : ℝ) :
    letI := T A ⊤
    IsOpen (Barrier A n K R) := by
  letI := T A ⊤
  have ct : Continuous (fun p : (Fin n → GlobalHolomorphic A) × X =>
      tupleValue A p.1 p.2) :=
    jointPi (globalValue A) (joint ch A)
  exact uniformOpen (fun F x => ‖tupleValue A F x‖) ct.norm K R

omit [SecondCountableTopology X] in
lemma growth (F g : Fin n → GlobalHolomorphic A) (x : X) (c k : ℕ)
    (h : ‖tupleValue A g x‖ = 1) :
    (c : ℝ) ≤ ‖tupleValue A (fun i => F i + c • g i ^ k) x‖ + ‖tupleValue A F x‖ := by
  have ex : ∃ i, 1 ≤ ‖tupleValue A g x i‖ := by
    by_contra! r
    exact (pi_norm_lt_iff one_pos |>.2 r).ne h
  obtain ⟨i,hi⟩ := ex
  obtain ⟨w,hw,_⟩ := residue A x
  have l (a : GlobalHolomorphic A) :
      globalValue A (a + c • g i ^ k) x =
      globalValue A a x + c • globalValue A (g i) x ^ k := by
    simp only [hw,globalGerm,map_add,map_nsmul,map_pow]
  refine le_trans ?_ (add_le_add (norm_le_pi_norm
    (tupleValue A (fun i => F i + c • g i ^ k) x) i) (norm_le_pi_norm (tupleValue A F x) i))
  unfold tupleValue
  rw [l]
  have b := norm_sub_le (globalValue A (F i) x + c • globalValue A (g i) x ^ k)
    (globalValue A (F i) x)
  rw [add_sub_cancel_left,nsmul_eq_mul,norm_mul,Complex.norm_natCast,norm_pow] at b
  rw [nsmul_eq_mul]
  exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (n := k) hi)) b

/-- Choose one frame around both the prescribed compact set and all compact tests.
A large multiple of a high power changes the tuple little on the tests while
forcing a large coordinate at every frontier point. -/
lemma barrierDense (mat : matchingType) (red : Expected.polyhedralReduction.{0})
    (st : IsStein A) (hn : 1 ≤ n) (hd : DimensionLE A n)
    {K : Set X} (hk : IsCompact K) (R : ℝ) :
    letI := T A ⊤
    Dense (Barrier A n K R) := by
  letI := T A ⊤
  obtain ⟨hg,_⟩ := (mat A _ (Oka.okaSpace A) ⊤).1
  letI : IsTopologicalAddGroup (GlobalHolomorphic A) := hg
  intro F
  rw [mem_closure_iff_nhds]
  intro N hN
  have h : (fun G => F + G) ⁻¹' N ∈ 𝓝 (0 : Fin n → GlobalHolomorphic A) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa)
  rw [nhds_pi] at h
  obtain ⟨I,_,V,hV,l⟩ := Filter.mem_pi.mp h
  choose L compact good using fun i => control (A := A) mat (hV i)
  obtain ⟨P,g,sub,fr⟩ := enclose red st hn hd (hk.union (isCompact_iUnion compact))
  have cf := fr.2.1.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have ct : Continuous (tupleValue A F) := continuous_pi fun i => cont (F i)
  obtain ⟨B,hB⟩ := cf.exists_bound_of_continuousOn ct.continuousOn
  obtain ⟨c,hc⟩ := exists_nat_gt (R+B)
  have lim (i) : ∀ᶠ k : ℕ in atTop, c • g i ^ k ∈ V i := by
    apply good i ⟨P,fr.1⟩ (fun x hx => sub (Or.inr (mem_iUnion.mpr ⟨i,hx⟩)))
    intro x hx
    obtain ⟨v,e,b⟩ := fr.2.2.1 x hx
    rw [← (tupleResidue g x v).mp e] at b
    exact (pi_norm_lt_iff one_pos).mp b i
  obtain ⟨k,u⟩ := (eventually_all.mpr lim).exists
  refine ⟨F + (fun i => c • g i ^ k),l (show (fun i => c • g i ^ k) ∈ I.pi V from
    fun i _ => u i),P,fr.1,fr.2.1,fun x hx => sub (Or.inl hx),fun x hx => ?_⟩
  obtain ⟨v,e,b⟩ := fr.2.2.2 x hx
  rw [← (tupleResidue g x v).mp e] at b
  exact lt_of_add_lt_add_right (lt_of_lt_of_le
    (lt_of_le_of_lt (add_le_add_right (hB x hx) R) hc) (growth F g x c k b))

open scoped Uniformity in
lemma baire (mat : matchingType) (A : ComplexSpace X) (n : ℕ) :
    letI := T A ⊤
    BaireSpace (Fin n → GlobalHolomorphic A) := by
  letI := T A ⊤
  obtain ⟨hg,_,_,_,hf,hc⟩ := (mat A _ (Oka.okaSpace A) ⊤).1
  letI : IsTopologicalAddGroup (GlobalHolomorphic A) := hg
  letI : FirstCountableTopology (GlobalHolomorphic A) := hf
  letI := IsTopologicalAddGroup.rightUniformSpace (GlobalHolomorphic A)
  letI := isUniformAddGroup_of_addCommGroup (G := GlobalHolomorphic A)
  letI : CompleteSpace (GlobalHolomorphic A) := hc
  haveI : (𝓤 (GlobalHolomorphic A)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  infer_instance

omit [SecondCountableTopology X] in
lemma escape (red : Expected.polyhedralReduction.{0}) (ch : chartType) (mat : matchingType)
    (st : IsStein A) (hn : 1 ≤ n) (hd : DimensionLE A n) :
    ∃ F : Fin n → GlobalHolomorphic A, ∀ (x : X) (R : ℝ), ∃ P : Set X, IsOpen P ∧
      IsCompact (closure P) ∧ x ∈ P ∧ ∀ y ∈ frontier P, R < ‖tupleValue A F y‖ := by
  letI := st.1
  letI := A.hausdorff
  letI := SpaceCharts.compactCharts A
  letI := T A ⊤
  letI : BaireSpace (Fin n → GlobalHolomorphic A) := baire mat A n
  let K := CompactExhaustion.choice X
  obtain ⟨F,hF⟩ := (dense_iInter_of_isOpen_nat
    (f := fun j => Barrier A n (K j) j)
    (fun j => barrierOpen ch _ _) (fun j => barrierDense mat red st hn hd (K.isCompact j) j)).nonempty
  refine ⟨F,fun x R => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_gt R
  obtain ⟨P,o,c,m,b⟩ := mem_iInter.mp hF (max j (K.find x))
  exact ⟨P,o,c,m (K.subset (le_max_right _ _) (K.mem_find x)),fun y hy =>
    lt_trans (hj.trans_le (Nat.cast_le.mpr (le_max_left _ _))) (b y hy)⟩
end FourVolumes.AN05.Escape
open Filter Topology Set Metric
namespace FourVolumes.AN05.Escape
variable {m d : ℕ}
set_option maxHeartbeats 600000

lemma compactCut {K : Set (Cn m)} (hk : IsCompact K)
    {E : Type} [TopologicalSpace E] {g : Cn m → E} (cg : ContinuousOn g K)
    {L : Set E} (hl : IsClosed L) : IsCompact (K ∩ g ⁻¹' L) := by
  haveI := isCompact_iff_compactSpace.mp hk
  have h := ((hl.preimage cg.domRestrict).isCompact.image
    (continuous_subtype_val (p := fun x => x ∈ K)))
  change IsCompact (Subtype.val '' ((Subtype.val : K → Cn m) ⁻¹' (g ⁻¹' L))) at h
  rwa [image_preimage_eq_inter_range, Subtype.range_val,inter_comm] at h

/-- The projection of the compact set of maximizers is open by the maximum
modulus principle on each local graph. This is impossible in positive dimension. -/
lemma graphMax {K : Set (Cn m)} (hk : IsCompact K) (hne : K.Nonempty)
    (π : Cn m → Cn d) (cp : Continuous π) (hd : 0 < d)
    (g : Cn m → ℂ) (cg : ContinuousOn g K)
    (graph : ∀ x ∈ K, IsMaxOn (fun z => ‖g z‖) K x →
      ∃ q : Cn d → Cn m, q (π x) = x ∧ ∀ᶠ z in 𝓝 (π x),
        q z ∈ K ∧ π (q z) = z ∧ DifferentiableAt ℂ (g ∘ q) z) : False := by
  obtain ⟨a,ha,hmax⟩ := hk.exists_isMaxOn hne cg.norm
  let S := K ∩ (fun z => ‖g z‖) ⁻¹' {‖g a‖}
  have cs : IsCompact S := compactCut hk cg.norm isClosed_singleton
  have co : IsOpen (π '' S) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,⟨hx,he⟩,rfl⟩
    change ‖g x‖ = ‖g a‖ at he
    obtain ⟨q,eq,hq⟩ := graph x hx (fun y hy => (hmax hy).trans_eq he.symm)
    have mx : IsLocalMax (norm ∘ (g ∘ q)) (π x) := by
      filter_upwards [hq] with z hz
      simp only [Function.comp_apply,eq,he]
      exact hmax hz.1
    have e := Complex.eventually_eq_of_isLocalMax_norm (hq.mono fun z hz => hz.2.2) mx
    filter_upwards [hq,e] with z hz ez
    refine ⟨q z,⟨hz.1,?_⟩,hz.2.1⟩
    change g (q z) = g (q (π x)) at ez
    change ‖g (q z)‖ = ‖g a‖
    rw [ez,eq,he]
  have c := cs.image cp
  have eq := IsClopen.eq_univ ⟨c.isClosed,co⟩ ⟨π a,a,⟨ha,rfl⟩,rfl⟩
  rw [eq] at c
  obtain ⟨B,b⟩ := c.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨k,hk⟩ := exists_nat_gt B
  have h := (norm_le_pi_norm (fun _ : Fin d => (k : ℂ)) ⟨0,hd⟩).trans (b _ (mem_univ _))
  rw [Complex.norm_natCast] at h
  exact hk.not_ge h

/-- Multiply a high power of the peak function by the discriminant. A nearby
ordinary point eventually beats the whole outer boundary. -/
lemma penalize {K B : Set (Cn m)} (hk : IsCompact K) (hb : IsCompact B) (sub : B ⊆ K)
    (f δ : Cn m → ℂ) (cf : ContinuousOn f K) (cd : ContinuousOn δ K)
    (h : ∀ x ∈ B, ‖f x‖ < ‖f 0‖) (pos : 0 < ‖f 0‖)
    (near : ∃ᶠ x in 𝓝 (0 : Cn m), x ∈ K ∧ δ x ≠ 0)
    (c0 : ContinuousAt f 0) :
    ∃ k : ℕ, ∀ x ∈ K, IsMaxOn (fun z => ‖f z ^ k * δ z‖) K x →
      x ∉ B ∧ δ x ≠ 0 := by
  obtain ⟨b,hb0,bf⟩ : ∃ b : ℝ, 0 ≤ b ∧ b < ‖f 0‖ ∧ ∀ x ∈ B, ‖f x‖ ≤ b := by
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact ⟨0,le_rfl,pos,by simp⟩
    obtain ⟨x,hx,mx⟩ := hb.exists_isMaxOn ne (cf.norm.mono sub)
    exact ⟨_,norm_nonneg _,h x hx,fun _ hy => mx hy⟩
  obtain ⟨y,⟨hy,dy⟩,fy⟩ := (near.and_eventually
    (c0.norm.eventually (lt_mem_nhds bf.1))).exists
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn cd
  have py := hb0.trans_lt fy
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb0 py.le)
    ((div_lt_one py).mpr fy)).mul_const C
  rw [zero_mul] at lim
  obtain ⟨k,ek⟩ := (lim.eventually (gt_mem_nhds (norm_pos_iff.mpr dy))).exists
  rw [div_pow,div_mul_eq_mul_div,(div_lt_iff₀ (pow_pos py k)),mul_comm ‖δ y‖] at ek
  refine ⟨k,fun x hx mx => ?_⟩
  have e : ‖f y ^ k * δ y‖ ≤ ‖f x ^ k * δ x‖ := mx hy
  rw [norm_mul,norm_pow,norm_mul,norm_pow] at e
  constructor
  · intro hxb
    exact ek.not_ge (e.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (bf.2 x hxb) _)
      (hC x hx) (norm_nonneg _) (pow_nonneg hb0 _)))
  · intro he
    rw [he,norm_zero,mul_zero] at e
    exact (mul_pos (pow_pos py _) (norm_pos_iff.mpr dy)).not_ge e

lemma excludePeak {U Z : Set (Cn m)} (hU : IsOpen U) (h0 : (0 : Cn m) ∈ U)
    {k : ℕ} (G : Cn m → Cn k) (cG : ContinuousOn G U)
    (eq : ∀ x ∈ U, x ∈ Z ↔ G x = 0)
    (π : Cn m → Cn d) (cp : Continuous π) (hd : 0 < d)
    (δ : Cn m → ℂ) (dδ : DifferentiableOn ℂ δ U)
    (near : ∃ᶠ x in 𝓝 (0 : Cn m), x ∈ Z ∧ δ x ≠ 0)
    (graph : ∀ x ∈ Z, δ x ≠ 0 →
      ∃ q : Cn d → Cn m, q (π x) = x ∧ ∀ᶠ z in 𝓝 (π x),
        q z ∈ Z ∧ π (q z) = z ∧ DifferentiableAt ℂ q z)
    (f : Cn m → ℂ) (df : Differentiable ℂ f) (pos : 0 < ‖f 0‖)
    (peak : ∀ᶠ x in 𝓝 (0 : Cn m), x ∈ Z → x ≠ 0 → ‖f x‖ < ‖f 0‖) : False := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hU.mem_nhds h0) peak)
  let K := closedBall (0 : Cn m) r ∩ Z
  have hK : IsCompact K := by
    have e : K = closedBall (0 : Cn m) r ∩ G ⁻¹' {0} := by
      ext x
      exact and_congr_right fun hx => eq x (sub hx).1
    rw [e]
    exact compactCut (isCompact_closedBall _ _) (cG.mono fun _ hx => (sub hx).1)
      isClosed_singleton
  have sk : K ⊆ U := fun _ hx => (sub hx.1).1
  have nk : ∃ᶠ x in 𝓝 (0 : Cn m), x ∈ K ∧ δ x ≠ 0 :=
    (near.and_eventually (eventually_mem_set.mpr (closedBall_mem_nhds _ hr))).mono
      fun _ h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩
  obtain ⟨j,mx⟩ := penalize hK (hK.inter_right (isOpen_ball (x := (0 : Cn m))
    (ε := r)).isClosed_compl) inter_subset_left f δ df.continuous.continuousOn
    (dδ.continuousOn.mono sk) (fun x hx => (sub hx.1.1).2 hx.1.2
      (fun e => hx.2 (e.symm ▸ mem_ball_self hr))) pos nk df.continuous.continuousAt
  obtain ⟨a,ha,_⟩ := nk.exists
  let g := fun x => f x ^ j * δ x
  have dg : DifferentiableOn ℂ g U := (df.differentiableOn.pow j).mul dδ
  apply graphMax hK ⟨a,ha⟩ π cp hd g (dg.continuousOn.mono sk)
  intro x hx hm
  obtain ⟨hb,hδ⟩ := mx x hx hm
  have bx : x ∈ ball (0 : Cn m) r := by_contra fun h => hb ⟨hx,h⟩
  obtain ⟨q,e,hq⟩ := graph x hx.2 hδ
  have cq := hq.self_of_nhds.2.2.continuousAt
  have ev := cq.eventually (isOpen_ball.eventually_mem (show q (π x) ∈ ball 0 r by rwa [e]))
  refine ⟨q,e,?_⟩
  filter_upwards [hq,ev] with z hz hv
  have m : q z ∈ K := ⟨ball_subset_closedBall hv,hz.1⟩
  exact ⟨m,hz.2.1,(dg.differentiableAt (hU.mem_nhds (sk m))).comp z hz.2.2⟩

def sizeSq (a : Cn m) : ℝ := ∑ i, ‖a i‖ ^ 2

lemma pointPeak (a : Cn m) :
    ∃ f : Cn m → ℂ, Differentiable ℂ f ∧ 0 < ‖f 0‖ ∧
      ∀ z ≠ 0, sizeSq (z + a) ≤ sizeSq a → ‖f z‖ < ‖f 0‖ := by
  let L := fun z : Cn m => ∑ i, star (a i) * z i
  refine ⟨fun z => Complex.exp (L z),Differentiable.cexp ?_,
    norm_pos_iff.mpr (Complex.exp_ne_zero _),fun z hz h => ?_⟩
  · unfold L
    fun_prop
  rw [Complex.norm_exp,Complex.norm_exp,Real.exp_lt_exp]
  have id (i : Fin m) : ‖(z+a) i‖ ^ 2 =
      ‖z i‖ ^ 2 + ‖a i‖ ^ 2 + 2 * (star (a i) * z i).re := by
    simp only [Pi.add_apply,Complex.sq_norm,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.star_def,
      Complex.conj_re,Complex.conj_im]
    ring
  have pos : 0 < sizeSq z := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hi)⟩
  simp only [sizeSq,id,Finset.sum_add_distrib,← Finset.mul_sum] at h
  simp only [L,Complex.re_sum,Pi.zero_apply,mul_zero,Complex.zero_re,Finset.sum_const_zero]
  unfold sizeSq at pos
  linarith

lemma nearbyDerived {S Z : Set (Cn m)}
    (h : ∀ᶠ x in 𝓝 (0 : Cn m), x ∈ S → x ∈ Z) :
    ∀ᶠ x in 𝓝 (0 : Cn m), x ∈ derivedSet S → x ∈ derivedSet Z := by
  filter_upwards [h.eventually_nhds] with x hx hs
  rw [mem_derivedSet,accPt_iff_frequently] at hs ⊢
  exact (hs.and_eventually hx).mono fun y hy => ⟨hy.1.1,hy.2 hy.1.2⟩

open Sheets GermGeometry

/-- A nonisolated irreducible germ admits a positive-dimensional finite projection.
The connected ordinary locus is dense, so the branch has no isolated points. -/
lemma branchPeak (S : OriginGerm m) (irr : IrreducibleGerm S)
    (Z : Set (Cn m)) (e : RepresentsGerm S Z) (acc : 0 ∈ derivedSet Z)
    (f : Cn m → ℂ) (df : Differentiable ℂ f) (pos : 0 < ‖f 0‖)
    (peak : ∀ᶠ x in 𝓝 (0 : Cn m), x ∈ Z → x ∈ derivedSet Z → x ≠ 0 → ‖f x‖ < ‖f 0‖) :
    False := by
  haveI : (germVanishingIdeal S).IsPrime := (primeIff S).mp irr
  obtain ⟨d,b,⟨a⟩⟩ := finiteProjectionAlgebra (germVanishingIdeal S)
  obtain ⟨X,hX,_,c,_,_,_,k,_,g,_,_,repX,ε,pe,boxes⟩ := Sheets.finiteLocalParametrization a
  have ex : X = S := hX.unique (zeroSelf S)
  subst X
  let r : Trans m d → ℝ := fun _ => ε / 2
  obtain ⟨η,pη,H⟩ := boxes r (fun _ => ⟨half_pos pe,half_lt_self pe⟩)
  let s : Polyradius d := ⟨fun _ => η / 2,fun _ => half_pos pη⟩
  obtain ⟨ad,_,conn,dense,_⟩ := H s (fun _ => half_lt_self pη)
  let U := base b ⁻¹' polydisc 0 s ∩ tube b r
  let W := U ∩ locus g
  have o : IsOpen U := productOpen b r s
  obtain ⟨hg,hδ,_,_,_,_,_,fib,sheets⟩ := ad
  have z : (0 : Cn m) ∈ W := (fib.symm.subset (Set.mem_singleton 0)).1
  have eq : ∀ᶠ x in 𝓝 (0 : Cn m), x ∈ W ↔ x ∈ Z := by
    unfold RepresentsGerm at repX e
    filter_upwards [o.mem_nhds z.1,Germ.coe_eq.mp (repX.trans e.symm)] with x hx h
    exact ⟨fun h' => Eq.mp h h'.2, fun h' => ⟨hx,Eq.mpr h h'⟩⟩
  obtain ⟨v,⟨vn,vz⟩,ve⟩ := ((accPt_iff_frequently.mp acc).and_eventually eq).exists
  have vw := ve.mpr vz
  have hd : 0 < d := by
    by_contra! hv
    haveI : Subsingleton (Fin d → ℂ) :=
      ⟨fun u v => funext fun i => False.elim (by have := i.isLt; omega)⟩
    have h : v ∈ W ∩ base b ⁻¹' {0} := ⟨vw,Subsingleton.elim _ _⟩
    exact vn (fib.subset h)
  have hw : Preperfect W := IsPreconnected.preperfect_of_nontrivial ⟨v,vw,0,z,vn⟩
    (conn.subset_closure (fun x hx => show x ∈ W from ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩) dense).2
  let δ := rep (projectionDelta a.Q) ∘ base b
  have db := baseDiff b
  have dδ : DifferentiableOn ℂ δ U :=
    (powerDifferentiable hδ).comp db.differentiableOn (fun _ h => h.1)
  have near : ∃ᶠ x in 𝓝 (0 : Cn m), x ∈ W ∧ δ x ≠ 0 :=
    (mem_closure_iff_frequently.mp (dense z)).mono fun _ hx =>
      ⟨⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩,hx.1.1.2⟩
  apply excludePeak (Z := W) o z.1 (fun x i => g i x)
    (continuousOn_pi.mpr fun i => (powerDifferentiable (hg i)).continuousOn)
    (fun x hx => ⟨fun h => funext h.2,fun h => ⟨hx,fun i => congrFun h i⟩⟩)
    (base b) db.continuous hd δ dδ near _ f df pos
  · filter_upwards [peak,eq,nearbyDerived (S := W) (Z := Z) (eq.mono fun _ h => h.mp)]
      with x h e k hx using h (e.mp hx) (k (hw x hx))
  · intro x hx hn
    obtain ⟨V,hv,_,q,hq,hq'⟩ := (sheets _ hx.1.1 hn).2
    have mx : x ∈ range (fun i => q i (base b x)) :=
      (hq' _ hv).2.symm.subset ⟨hx,rfl⟩
    obtain ⟨i,hi⟩ := mx
    refine ⟨q i,hi,?_⟩
    filter_upwards [(hq i).1.mem_nhds hv] with t ht
    have mt := (hq' t ht).2.subset (show q i t ∈ range (fun j => q j t) from ⟨i,rfl⟩)
    exact ⟨mt.1,mt.2,((holomorphicMapIff (hq i).1).mp (hq i)).differentiableAt
      ((hq i).1.mem_nhds ht)⟩

lemma noPeak (S : OriginGerm m) (Z : Set (Cn m)) (e : RepresentsGerm S Z)
    (acc : 0 ∈ derivedSet Z)
    (f : Cn m → ℂ) (df : Differentiable ℂ f) (pos : 0 < ‖f 0‖)
    (peak : ∀ᶠ x in 𝓝 (0 : Cn m), x ∈ Z → x ∈ derivedSet Z → x ≠ 0 → ‖f x‖ < ‖f 0‖) :
    False := by
  induction S using (germDCC m).induction generalizing Z with
  | h S ih =>
    by_cases hi : IrreducibleGerm S
    · exact branchPeak S hi Z e acc f df pos peak
    have ne : S.val ≠ Germ.const False := by
      intro h
      have ev : ∀ᶠ x in 𝓝 (0 : Cn m), (x ∈ Z) = False := Germ.coe_eq.mp (e.trans h)
      obtain ⟨x,⟨_,hx⟩,ex⟩ := ((accPt_iff_frequently.mp acc).and_eventually ev).exists
      exact Eq.mp ex hx
    unfold IrreducibleGerm at hi
    push Not at hi
    obtain ⟨T,R,ht,hr,eq⟩ := hi ne
    obtain ⟨_,B,_,_,eb⟩ := T.property
    obtain ⟨_,C,_,_,ec⟩ := R.property
    rw [← eb,← ec,Germ.map₂_coe] at eq
    have ev : ∀ᶠ x in 𝓝 (0 : Cn m), (x ∈ B ∨ x ∈ C) ↔ x ∈ Z :=
      (Germ.coe_eq.mp (eq.trans e.symm)).mono fun _ h => Iff.of_eq h
    have fr : ∃ᶠ x in 𝓝 (0 : Cn m), (x ≠ 0 ∧ x ∈ B) ∨ (x ≠ 0 ∧ x ∈ C) :=
      ((accPt_iff_frequently.mp acc).and_eventually ev).mono fun _ h =>
        and_or_left.mp ⟨h.1.1,h.2.mpr h.1.2⟩
    rcases frequently_or_distrib.mp fr with b | c
    · apply ih T ht B eb (accPt_iff_frequently.mpr b)
      filter_upwards [peak,ev,nearbyDerived (S := B) (Z := Z)
        (ev.mono fun _ h hx => h.mp (Or.inl hx))] with x h e k hx hy using h (e.mp (Or.inl hx)) (k hy)
    · apply ih R hr C ec (accPt_iff_frequently.mpr c)
      filter_upwards [peak,ev,nearbyDerived (S := C) (Z := Z)
        (ev.mono fun _ h hx => h.mp (Or.inr hx))] with x h e k hx hy using h (e.mp (Or.inr hx)) (k hy)
end FourVolumes.AN05.Escape
open CategoryTheory TopologicalSpace Opposite Filter Topology TopCat.Presheaf Set
namespace FourVolumes.AN05.Escape
open SectionTopology Polyhedron
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{0}} {A : ComplexSpace X} {n m : ℕ}

lemma analyticImage (e : AnalyticChart A.toLocalComplexSheaf m)
    (p : e.domain) (F : Fin n → GlobalHolomorphic A) (v : Cn n)
    {P : Set X} (o : IsOpen P) (hp : p.val ∈ P) :
    ∃ S : OriginGerm m, RepresentsGerm S
      ((fun y : e.domain => e.coord y - e.coord p) ''
       {y : e.domain | y.val ∈ P ∧ tupleValue A F y.val = v}) := by
  let a := e.coord p
  let t := fun z : Cn m => z + a
  have dt : Differentiable ℂ t := differentiable_id.add (differentiable_const _)
  have t0 : t 0 = a := zero_add _
  choose V f hf W l i mW r using fun j =>
    SpaceCharts.sectionExtension e p ⊤ (by trivial) (F j)
  have hv (j) : a ∈ V j := (r j ⟨p.val,mW j⟩).choose
  have h : ∀ᶠ y in 𝓝 p, y.val ∈ P ∧ ∀ j, y.val ∈ W j :=
    (continuous_subtype_val.continuousAt.eventually (o.eventually_mem hp)).and
      (eventually_all.mpr fun j => continuous_subtype_val.continuousAt.eventually
        ((W j).isOpen.eventually_mem (mW j)))
  rw [e.embedding.isInducing.nhds_eq_comap] at h
  obtain ⟨L,hL,sL⟩ := mem_comap.mp h
  have hn : ∀ᶠ z in 𝓝 (0 : Cn m), t z ∈ L ∧ t z ∈ e.ambient ∧ ∀ j, t z ∈ V j := by
    apply (show Tendsto t (𝓝 0) (𝓝 a) from t0 ▸ dt.continuous.tendsto 0).eventually (p := fun z => z ∈ L ∧ z ∈ e.ambient ∧ ∀ j, z ∈ V j)
    exact (eventually_mem_set.mpr hL).and ((e.ambient.isOpen.eventually_mem (e.inside p)).and
      (eventually_all.mpr fun j => (V j).isOpen.eventually_mem (hv j)))
  obtain ⟨U,sU,ou,u0⟩ := _root_.mem_nhds_iff.mp hn
  let B := fun j z => e.eqn j (t z)
  let C := fun j z => f j (t z) - v j
  let G := Fin.append B C
  have hg (j) : HolomorphicOn (G j) U := by
    apply (holomorphicIff ou).mpr
    unfold G
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact (powerDifferentiable (e.holo j)).comp dt.differentiableOn fun z hz => (sU hz).2.1
    | right j =>
      rw [Fin.append_right]
      exact ((powerDifferentiable (hf j)).comp dt.differentiableOn
        (fun z hz => (sU hz).2.2 j)).sub (differentiableOn_const _)
  let Z := {z | z ∈ U ∧ ∀ j, G j z = 0}
  have hz : IsAnalyticSubset U Z :=
    ⟨ou,fun _ h => h.1,fun _ h => ⟨U,ou,h,Subset.rfl,_,G,hg,fun _ k =>
      ⟨fun m => m.2,fun m => ⟨k,m⟩⟩⟩⟩
  refine ⟨⟨_,U,Z,u0,hz,rfl⟩,?_⟩
  apply Germ.coe_eq.mpr
  filter_upwards [ou.mem_nhds u0] with z hu
  have hz' := sU hu
  have ev (y : e.domain) (ey : e.coord y = t z) :
      y.val ∈ P ∧ ∀ j, tupleValue A F y.val j = f j (t z) := by
    have hy := sL (show y ∈ e.coord ⁻¹' L from (show e.coord y ∈ L from ey.symm ▸ hz'.1))
    refine ⟨hy.1,fun j => ?_⟩
    obtain ⟨hy',e'⟩ := r j ⟨y.val,hy.2 j⟩
    rw [← ey]
    exact Polyhedron.value e y (F j) _ e'.symm
  apply propext
  constructor
  · rintro ⟨y,⟨_,hy⟩,ey⟩
    have e' : e.coord y = t z := sub_eq_iff_eq_add.mp ey
    have a' := (ev y e').2
    have me : t z ∈ Set.range e.coord := ⟨y,e'⟩
    rw [e.image] at me
    refine ⟨hu,fun j => ?_⟩
    unfold G
    induction j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact me.2 j
    | right j =>
      rw [Fin.append_right]
      exact sub_eq_zero.mpr ((a' j).symm.trans (congrFun hy j))
  · rintro ⟨_,h⟩
    have me : t z ∈ Set.range e.coord := by
      rw [e.image]
      refine ⟨hz'.2.1,fun j => ?_⟩
      simpa only [G,Fin.append_left] using h (Fin.castAdd n j)
    obtain ⟨y,ey⟩ := me
    refine ⟨y,⟨(ev y ey).1,funext fun j => ((ev y ey).2 j).trans ?_⟩,
      sub_eq_iff_eq_add.mpr ey⟩
    apply sub_eq_zero.mp
    simpa only [G,Fin.append_right] using h (Fin.natAdd e.count j)

/-- At an accumulation point maximizing squared coordinate length, a complex
linear functional followed by the exponential gives a forbidden strict peak. -/
lemma chartPeak (e : AnalyticChart A.toLocalComplexSheaf m) (p : e.domain)
    (F : Fin n → GlobalHolomorphic A) (v : Cn n) {P : Set X} (o : IsOpen P)
    (hp : p.val ∈ P) (K : Set X) (eK : K = {y | y ∈ P ∧ tupleValue A F y = v})
    (acc : p.val ∈ derivedSet K)
    (mx : ∀ y : e.domain, y.val ∈ derivedSet K → sizeSq (e.coord y) ≤ sizeSq (e.coord p)) :
    False := by
  let B := (Subtype.val : e.domain → X) ⁻¹' K
  let u := fun y : e.domain => e.coord y - e.coord p
  have emb : IsEmbedding u := (Homeomorph.subRight (e.coord p)).isEmbedding.comp e.embedding
  obtain ⟨S,hS⟩ := analyticImage e p F v o hp
  have hs : RepresentsGerm S (u '' B) := by
    unfold B
    rw [eK]
    exact hS
  have m : p ∈ derivedSet B := by
    have a := e.domain.isOpen.isOpenEmbedding_subtypeVal.accPt_comap_iff.mpr
      (show AccPt (Subtype.val p) (𝓟 K) from acc)
    rw [comap_principal] at a
    exact a
  have az : (0 : Cn _) ∈ derivedSet (u '' B) :=
    emb.continuous.image_derivedSet emb.injective ⟨p,m,sub_self _⟩
  obtain ⟨f,df,pos,peak⟩ := pointPeak (e.coord p)
  apply noPeak S _ hs az f df pos
  apply Eventually.of_forall
  rintro _ ⟨y,_,rfl⟩ hy hn
  have d : y.val ∈ derivedSet K := by
    rw [mem_derivedSet,accPt_iff_nhds]
    intro V hv
    have mV : (Subtype.val : e.domain → X) ⁻¹' V ∈ 𝓝 y :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hv
    rw [emb.isInducing.nhds_eq_comap] at mV
    obtain ⟨W,hW,l⟩ := mem_comap.mp mV
    obtain ⟨_,⟨hw,⟨w,wb,rfl⟩⟩,ne⟩ := accPt_iff_nhds.mp hy W hW
    exact ⟨w.val,⟨l hw,wb⟩,fun h => ne (congrArg u (Subtype.ext h))⟩
  apply peak _ hn
  simpa only [u,sub_add_cancel] using mx y d

lemma discrete (st : IsStein A) (F : Fin n → GlobalHolomorphic A)
    (bar : ∀ (x : X) (R : ℝ), ∃ P : Set X, IsOpen P ∧ IsCompact (closure P) ∧
      x ∈ P ∧ ∀ y ∈ frontier P, R < ‖tupleValue A F y‖) (v : Cn n) :
    IsDiscrete {x : X | tupleValue A F x = v} := by
  letI := A.hausdorff
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  by_contra bad
  have ax : x ∈ derivedSet {y : X | tupleValue A F y = v} := neBot_iff.mpr bad
  obtain ⟨P,o,c,m,b⟩ := bar x ‖v‖
  let K := {y | y ∈ P ∧ tupleValue A F y = v}
  have hc : IsCompact K := by
    have eq : K = closure P ∩ tupleValue A F ⁻¹' {v} := by
      ext y
      refine ⟨fun h => ⟨subset_closure h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
      by_contra hp
      have h' := b y ⟨h.1,fun hy => hp (interior_subset hy)⟩
      rw [show tupleValue A F y = v from h.2] at h'
      exact lt_irrefl _ h'
    rw [eq]
    exact c.inter_right (isClosed_singleton.preimage (continuous_pi fun i => cont (F i)))
  have mk : x ∈ derivedSet K := by
    rw [mem_derivedSet,accPt_iff_frequently] at ax ⊢
    exact (ax.and_eventually (o.eventually_mem m)).mono fun _ h => ⟨h.1.1,h.2,h.1.2⟩
  have sub := (isClosed_iff_derivedSet_subset K).mp hc.isClosed
  have cd := hc.of_isClosed_subset (isClosed_derivedSet _) sub
  obtain ⟨L,cl,kl,eq⟩ := fixedHull st hc
  obtain ⟨_,W,k,G,_,_,l,_,_,_,_,_,_,_,_,_,charts⟩ :=
    polyhedron A st L univ cl eq isOpen_univ (subset_univ _)
  have ct : Continuous (fun y => sizeSq (tupleValue A G y)) := by
    unfold sizeSq tupleValue
    exact continuous_finsetSum _ fun i _ => (cont (G i)).norm.pow _
  obtain ⟨z,hz,mz⟩ := cd.exists_isMaxOn ⟨x,mk⟩ ct.continuousOn
  obtain ⟨e,he,_,_,ev,_⟩ := charts z (l (kl (sub hz)))
  apply chartPeak e ⟨z,he⟩ F v o (sub hz).1 K rfl hz
  intro y hy
  rw [ev,ev]
  exact mz hy

end FourVolumes.AN05.Escape

namespace FourVolumes.AN05
open SectionTopology

/-- Conditional form of the first construction in d03:proper. -/
theorem escapingTuple_conditional
    (red : Expected.polyhedralReduction.{0}) (ch : chartType) (mat : matchingType) :
    Expected.escapingTuple := by
  intro X A n st hn hd
  obtain ⟨F,h⟩ := Escape.escape red ch mat st hn hd
  exact ⟨F,Escape.discrete st F h,Escape.compactLevel _ (continuous_pi fun i =>
    Polyhedron.cont (F i)) h⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«escapingTuple» : _root_.«FourVolumes».«AN05».«Expected».«escapingTuple» :=
  @_root_.«FourVolumes».«AN05».«escapingTuple_conditional» (@_root_.«FourVolumes».«AN05».«polyhedralReduction».{0}) (@_root_.«FourVolumes».«AN05».«SectionTopology».«chart») (@_root_.«FourVolumes».«AN05».«SectionTopology».«matching»)
