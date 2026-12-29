import Mathlib.RingTheory.LocalRing.RingHom.Basic
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_NOETHERIAN
import Mathlib.RingTheory.Filtration
import Mathlib.Topology.UniformSpace.CompactConvergence
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_RUNGE
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_EXTENSION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_POLYHEDRON
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D03_EXTENSION
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SectionTopology
noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter Topology TopCat.Presheaf
namespace FourVolumes.AN05.Runge
open SectionTopology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{0}} {A : ComplexSpace X}

lemma constantSection (A : ComplexSpace X) (U : Opens X) (f : U → ℂ)
    (hf : IsLocallyConstant f) :
    ∃ s : Scalars A.ring U, ∀ x : U, germ A.ring.obj U x.val x.property s =
      globalGerm A (A.scalar ⊤ (f x)) x.val := by
  let V : U → Opens X := fun x => ⟨Subtype.val '' {y : U | f y = f x},
    U.isOpen.isOpenMap_subtype_val _ (hf.isOpen_fiber _)⟩
  have k (x : U) : V x ≤ U := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  have m (x : U) : x.val ∈ V x := ⟨x,rfl,rfl⟩
  have cov : U ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m _⟩
  have glue : ∃! s : Scalars A.ring U, ∀ x : U,
      A.ring.obj.map (homOfLE (k x)).op s = A.scalar (V x) (f x) := by
    apply TopCat.Sheaf.existsUnique_gluing' (C := RingCat) A.ring V U
      (fun x => homOfLE (k x)) cov (fun x => A.scalar (V x) (f x))
    intro x y
    apply TopCat.Presheaf.section_ext
    intro z hz
    obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := hz
    have h : f x = f y := ha.symm.trans ((congrArg f (Subtype.ext (ea.trans eb.symm))).trans hb)
    rw [A.natural,A.natural]
    congr 1
    exact congrArg _ h
  obtain ⟨s,hs,_⟩ := glue
  refine ⟨s,fun x => ?_⟩
  unfold globalGerm
  rw [← germ_res_apply A.ring.obj (homOfLE (k x)) x.val (m x) s, hs,
    ← germ_res_apply A.ring.obj (homOfLE (show V x ≤ ⊤ from le_top)) x.val (m x)
      (A.scalar ⊤ (f x)), A.natural]

lemma prescriptionOfApproximation (approx : approximationType) : prescriptionType := by
  intro X A st K hk he U ku f hf
  obtain ⟨s,hs⟩ := constantSection A U f hf
  exact ⟨s,hs,approx A st K hk he U ku s⟩

lemma localConstantValue {U : Opens X} {s : Scalars A.ring U} (x : U) (c : ℂ)
    (h : germ A.ring.obj U x.val x.property s = globalGerm A (A.scalar ⊤ c) x.val) :
    localValue A U s x = c := by
  have eq : localValue A U s x = globalValue A (A.scalar ⊤ c) x.val := by
    let e := (A.cover x.val).choose_spec.choose
    let y : e.domain := ⟨x.val,(A.cover x.val).choose_spec.choose_spec⟩
    exact congrArg (fun t => germValue (e.coord y) (e.onto y t).choose) h
  obtain ⟨v,hv,hc,_⟩ := Polyhedron.residue A x.val
  exact eq.trans ((hv _).trans (hc c))

lemma clopenOfPrescription (prescribe : prescriptionType) : clopenType := by
  classical
  intro X A st K hk he L lk hl
  let := A.hausdorff
  let := isCompact_iff_compactSpace.mp hk
  have cl : IsCompact L := by
    have e : Subtype.val '' {x : K | x.val ∈ L} = L :=
      Set.Subset.antisymm (by rintro _ ⟨x,h,rfl⟩; exact h)
        (fun x h => ⟨⟨x,lk h⟩,h,rfl⟩)
    exact e ▸ hl.isClosed.isCompact.image continuous_subtype_val
  have cr : IsCompact (K \ L) := by
    have e : Subtype.val '' {x : K | x.val ∈ L}ᶜ = K \ L :=
      Set.Subset.antisymm (by rintro _ ⟨x,h,rfl⟩; exact ⟨x.property,h⟩)
        (fun x h => ⟨⟨x,h.1⟩,h.2,rfl⟩)
    exact e ▸ hl.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  refine ⟨cl,Set.Subset.antisymm (fun x hx => ⟨⟨x,hx⟩,fun s =>
    le_csSup (cl.bddAbove_image (Polyhedron.cont s).norm.continuousOn)
      (Set.mem_image_of_mem _ hx)⟩) ?_⟩
  obtain ⟨V,W,ov,ow,lv,rw,d⟩ := SeparatedNhds.of_isCompact_isCompact cl cr
    (Set.disjoint_sdiff_right)
  let U : Opens X := ⟨V ∪ W,ov.union ow⟩
  have ku : K ⊆ U := fun x h => (em (x ∈ L)).elim (fun l => Or.inl (lv l))
    (fun l => Or.inr (rw ⟨h,l⟩))
  let f : U → ℂ := fun x => if x.val ∈ V then 0 else 1
  have cf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    rcases x.property with hv|hw
    · filter_upwards [(ov.preimage (continuous_subtype_val (p := fun z => z ∈ U))).mem_nhds
        (show x.val ∈ V from hv)] with y hy
      exact (ite_eq_left hy).trans (ite_eq_left hv).symm
    · filter_upwards [(ow.preimage (continuous_subtype_val (p := fun z => z ∈ U))).mem_nhds
        (show x.val ∈ W from hw)] with y hy
      exact (ite_eq_right (Set.disjoint_right.mp d hy)).trans (ite_eq_right (Set.disjoint_right.mp d hw)).symm
  obtain ⟨s,hs,_,_,_,p,_,_,_,_,_,hu,_⟩ := prescribe A st K hk he U ku f cf
  obtain ⟨j,hj⟩ := (hu (1/3) (by norm_num)).exists
  intro x hx
  have xk : x ∈ K := by
    rw [he]
    exact ⟨hx.1.mono lk,fun t => (hx.2 t).trans
      (csSup_le_csSup (hk.bddAbove_image (Polyhedron.cont t).norm.continuousOn)
        (hx.1.image _) (Set.image_mono lk))⟩
  by_contra xl
  have b : ‖globalValue A (p j) x‖ ≤ 1/3 := by
    apply (hx.2 (p j)).trans
    apply csSup_le (hx.1.image _)
    rintro _ ⟨y,yl,rfl⟩
    have h := hj ⟨y,ku (lk yl)⟩ (lk yl)
    rw [localConstantValue _ _ (hs _),show f ⟨y,ku (lk yl)⟩ = 0 from ite_eq_left (lv yl),
      sub_zero] at h
    exact h.le
  have h := hj ⟨x,ku xk⟩ xk
  rw [localConstantValue _ _ (hs _),show f ⟨x,ku xk⟩ = 1 from
    ite_eq_right (Set.disjoint_right.mp d (rw ⟨xk,xl⟩))] at h
  change ‖globalValue A (p j) x - 1‖ < 1/3 at h
  have t := norm_sub_norm_le (1 : ℂ) (globalValue A (p j) x)
  rw [norm_one,norm_sub_rev] at t
  linarith

open Polyhedron
variable {n : ℕ}

def partialSum (c : MultiIndex n → ℂ) (t : Finset (MultiIndex n)) (z : Cn n) :=
  ∑ α ∈ t, c α * multiPow z α

/-- One coefficient family works for every compact subset of the open polydisk. -/
lemma compactTaylor {f : Cn n → ℂ} (hf : HolomorphicOn f (disk n)) :
    ∃ (c : MultiIndex n → ℂ) (t : ℕ → Finset (MultiIndex n)),
      ∀ L : Set (Cn n), IsCompact L → L ⊆ disk n →
        TendstoUniformlyOn (fun j => partialSum c (t j)) f atTop L := by
  obtain ⟨t,ht⟩ := exists_seq_tendsto (atTop : Filter (Finset (MultiIndex n)))
  let c := fun α => mixedDeriv α f 0 / (multiFactorial α : ℂ)
  refine ⟨c,t,fun L hl hd => ?_⟩
  have bound (i : Fin n) : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ z ∈ L, ‖z i‖ ≤ b := by
    rcases L.eq_empty_or_nonempty with h|h
    · exact ⟨1/2,by norm_num,by norm_num,by simp [h]⟩
    obtain ⟨x,hx,hmax⟩ := hl.exists_isMaxOn h (continuous_apply i).norm.continuousOn
    obtain ⟨b,hb,hb'⟩ := exists_between (hd hx i)
    exact ⟨b,(norm_nonneg _).trans_lt hb,hb',fun z hz => (hmax hz).trans hb.le⟩
  choose b hb bl hu using bound
  let s : Polyradius n := ⟨b,hb⟩
  choose a ha al using fun i => exists_between (bl i)
  let r : Polyradius n := ⟨a,fun i => (hb i).trans (ha i)⟩
  have sub : closedPolydisc 0 r ⊆ disk n := by
    intro z hz i
    simpa using (hz i).trans_lt (al i)
  have d := powerDifferentiable hf
  have sep : SeparatelyHolomorphicOn f (disk n) := by
    refine ⟨diskOpen,fun z hz i => ?_⟩
    have h : Function.update z i (z i) ∈ disk n := by simpa using hz
    exact (d.differentiableAt (diskOpen.mem_nhds h)).comp _
      (hasDerivAt_update z i (z i)).differentiableAt
  obtain ⟨_,_,c',_,hc',conv⟩ := (productCauchy sub d.continuousOn sep).2
  have eq : c' = c := funext fun α => (hc' α).1
  subst c'
  have inc : L ⊆ closedPolydisc 0 s := fun z hz i => by simpa using hu i z hz
  unfold partialSum
  simpa only [sub_zero] using
    ((conv s ha).seq_tendstoUniformlyOn t ht).mono inc

lemma simultaneous (matchTop : matchingType) (st : IsStein A)
    {K : Set X} (hk : IsCompact K) {U W : Opens X} (kw : K ⊆ W)
    (s : Scalars A.ring U) (p : ℕ → GlobalHolomorphic A)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : U, x.val ∈ K →
      ‖globalValue A (p j) x.val - localValue A U s x‖ < ε)
    (hc : ∀ G : Opens X, IsCompact (closure (G : Set X)) → closure (G : Set X) ⊆ W →
      ∀ h : G ≤ U, letI := canonical A (O A) G
      Tendsto (fun j => restrict (O A) (show G ≤ ⊤ from le_top) (p j)) atTop
        (𝓝 (restrict (O A) h s))) : Tests A K U s p := by
  let := st.1
  intro m G hG h q cq z ε he
  refine (hu ε he).and (eventually_all.mpr fun i => ?_)
  let := canonical A (O A) (G i)
  obtain ⟨hg,_⟩ := (matchTop A (O A) (Oka.okaSpace A) (G i)).1
  have sub := (hG i).trans interior_subset
  have lim := hc (G i) (hk.of_isClosed_subset isClosed_closure sub) (sub.trans kw) (h i)
  have e := ((cq i).tendsto _).comp (lim.sub_const (restrict (O A) (h i) s))
  rw [sub_self,z] at e
  exact e.eventually (gt_mem_nhds he)

section Polynomial
local instance sectionsComm (A : ComplexSpace X) : CommRing (GlobalHolomorphic A) :=
  { (inferInstance : Ring (GlobalHolomorphic A)) with mul_comm := A.comm ⊤ }

def evaluate (F : Fin n → GlobalHolomorphic A) (c : MultiIndex n → ℂ)
    (t : Finset (MultiIndex n)) : GlobalHolomorphic A :=
  ∑ α ∈ t, A.scalar ⊤ (c α) * ∏ i, F i ^ α i

lemma polynomial (F : Fin n → GlobalHolomorphic A) (c : MultiIndex n → ℂ)
    (t : Finset (MultiIndex n)) :
    evaluate F c t ∈ Subring.closure (Set.range (A.scalar ⊤) ∪ Set.range F) := by
  let S := Subring.closure (Set.range (A.scalar ⊤) ∪ Set.range F)
  exact S.sum_mem fun α _ => S.mul_mem (Subring.subset_closure (Or.inl ⟨c α,rfl⟩))
    (S.prod_mem fun i _ => S.pow_mem (Subring.subset_closure (Or.inr ⟨i,rfl⟩)) _)

lemma evaluateValue (F : Fin n → GlobalHolomorphic A) (c : MultiIndex n → ℂ)
    (t : Finset (MultiIndex n)) (x : X) :
    globalValue A (evaluate F c t) x = partialSum c t (tupleValue A F x) := by
  obtain ⟨v,hv,hc,_⟩ := residue A x
  let e : GlobalHolomorphic A →+* ℂ :=
    v.comp (germ A.ring.obj ⊤ x (by trivial)).hom
  have he (s : GlobalHolomorphic A) : globalValue A s x = e s := hv s
  have ec (z : ℂ) : e (A.scalar ⊤ z) = z := hc z
  simp only [evaluate,partialSum,multiPow,tupleValue,he,map_sum,map_mul,map_prod,map_pow,ec]

lemma uniformPull {f : Cn n → ℂ} {K : Set X} (hk : IsCompact K)
    {U : Opens X} (s : Scalars A.ring U) (F : Fin n → GlobalHolomorphic A)
    (hd : Set.MapsTo (tupleValue A F) K (disk n))
    (hv : ∀ x : U, x.val ∈ K → localValue A U s x = f (tupleValue A F x.val))
    (c : MultiIndex n → ℂ) (t : ℕ → Finset (MultiIndex n))
    (conv : ∀ L : Set (Cn n), IsCompact L → L ⊆ disk n →
      TendstoUniformlyOn (fun j => partialSum c (t j)) f atTop L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : U, x.val ∈ K →
      ‖globalValue A (evaluate F c (t j)) x.val - localValue A U s x‖ < ε := by
  intro ε he
  have ct : Continuous (tupleValue A F) := continuous_pi fun i => cont (F i)
  have lim := conv _ (hk.image ct) hd.image_subset
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε he] with j hj
  intro x hx
  rw [evaluateValue,hv x hx,← dist_eq_norm,dist_comm]
  exact hj _ (Set.mem_image_of_mem _ hx)

end Polynomial
/-- It suffices to exhibit convergence in one local presentation around
each point. Second countability lets us use the frozen matching theorem. -/
lemma localConvergence (matchTop : matchingType) (st : IsStein A)
    (G : Opens X) (p : ℕ → Sections (O A) G) (s : Sections (O A) G)
    (loc : ∀ x : G, ∃ P : On A (O A) G, x.val ∈ P.val.W ∧
      letI := P.val.space
      Tendsto (fun j => restrict (O A) P.property (p j)) atTop
        (𝓝 (restrict (O A) P.property s))) :
    letI := canonical A (O A) G
    Tendsto p atTop (𝓝 s) := by
  let := st.1
  choose P hp lim using loc
  obtain ⟨T,ct,et⟩ := isOpen_iUnion_countable (fun x => ((P x).val.W : Set X))
    (fun x => (P x).val.W.isOpen)
  have cov : Covers A (O A) G (P '' T) := by
    intro x hx
    have h : x ∈ ⋃ i ∈ T, ((P i).val.W : Set X) := by
      rw [et]
      exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hp _⟩
    obtain ⟨i,hi,hx'⟩ := Set.mem_iUnion₂.mp h
    exact ⟨P i,⟨i,hi,rfl⟩,hx'⟩
  have eq := (matchTop A (O A) (Oka.okaSpace A) G).2 _ (ct.image P) cov
  rw [eq,nhds_iInf,tendsto_iInf]
  rintro ⟨_,i,_,rfl⟩
  unfold test
  let := (P i).val.space
  rw [nhds_induced,tendsto_comap_iff]
  exact lim i

/-- Assemble the estimates once an ambient extension has been obtained
with its local section convergence. -/
lemma assemble (matchTop : matchingType) (st : IsStein A)
    {K : Set X} (hk : IsCompact K) {U W : Opens X} (s : Scalars A.ring U)
    (kw : K ⊆ W) (cw : IsCompact (closure (W : Set X))) (wu : closure (W : Set X) ⊆ U)
    (F : Fin n → GlobalHolomorphic A) (emb : PolydiskEmbedding A F W)
    (f : Cn n → ℂ) (hf : HolomorphicOn f (disk n))
    (hv : ∀ x : U, x.val ∈ K → localValue A U s x = f (tupleValue A F x.val))
    (pull : ∀ (c : MultiIndex n → ℂ) (t : ℕ → Finset (MultiIndex n)),
      (∀ L : Set (Cn n), IsCompact L → L ⊆ disk n →
        TendstoUniformlyOn (fun j => partialSum c (t j)) f atTop L) →
      ∀ G : Opens X, IsCompact (closure (G : Set X)) → closure (G : Set X) ⊆ W →
      ∀ h : G ≤ U, letI := canonical A (O A) G
      Tendsto (fun j => restrict (O A) (show G ≤ ⊤ from le_top) (evaluate F c (t j)))
        atTop (𝓝 (restrict (O A) h s))) :
    Approx A K U s := by
  obtain ⟨c,t,conv⟩ := compactTaylor hf
  have hd : Set.MapsTo (tupleValue A F) K (disk n) := by
    obtain ⟨g,hg,_⟩ := emb
    intro x hx
    exact hg ⟨x,kw hx⟩ ▸ (g ⟨x,kw hx⟩).property
  have hu := uniformPull hk s F hd hv c t conv
  exact ⟨W,n,F,fun j => evaluate F c (t j),kw,cw,wu,emb,fun j => polynomial F c (t j),
    hu,pull c t conv,simultaneous matchTop st hk kw s _ hu (pull c t conv)⟩

/-- Compact convergence of ambient representatives passes to a presentation
by the quotient topology. This does not require injectivity of evaluation. -/
lemma patchConvergence (P : Patch A (O A))
    (a : ℕ → Fin P.rank → Coeff P.D) (b : Fin P.rank → Coeff P.D)
    (h : ∀ i, ∀ K : Set P.D, IsCompact K →
      TendstoUniformlyOn (fun j x => (a j i).val x) (b i).val atTop K) :
    letI := P.space
    Tendsto (fun j => P.lift (a j)) atTop (𝓝 (P.lift b)) := by
  have e : Tendsto a atTop (𝓝 b) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_subtype_rng.mpr
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr (h i)
  let := P.space
  have ct : Continuous P.lift := continuous_coinduced_rng
  exact (ct.tendsto b).comp e

/-- A sheaf section can be specified by locally represented stalk data. -/
lemma realize (A : ComplexSpace X) (U : Opens X) (v : ∀ x : U, analyticStalk A.ring x.val)
    (loc : ∀ x : U, ∃ (V : Opens X) (h : V ≤ U) (s : Scalars A.ring V), x.val ∈ V ∧
      ∀ y : V, germ A.ring.obj V y.val y.property s = v ⟨y.val,h y.property⟩) :
    ∃ s : Scalars A.ring U, ∀ x : U, germ A.ring.obj U x.val x.property s = v x := by
  choose V h s m e using loc
  have cov : U ≤ iSup V := fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,m _⟩
  have glue : ∃! t : Scalars A.ring U, ∀ x : U,
      A.ring.obj.map (homOfLE (h x)).op t = s x := by
    apply TopCat.Sheaf.existsUnique_gluing' (C := RingCat) A.ring V U
      (fun x => homOfLE (h x)) cov s
    intro x y
    apply TopCat.Presheaf.section_ext A.ring
    intro z hz
    rw [germ_res_apply,germ_res_apply]
    exact (e x ⟨z,hz.1⟩).trans (e y ⟨z,hz.2⟩).symm
  obtain ⟨t,ht,_⟩ := glue
  refine ⟨t,fun x => ?_⟩
  rw [← germ_res_apply A.ring.obj (homOfLE (h x)) x.val (m x) t, ht]
  exact e x ⟨x.val,m x⟩

lemma chartSection (e : AnalyticChart A.toLocalComplexSheaf n)
    (D : Opens (Cn n)) (V : Opens X) (h : V ≤ e.domain)
    (inside : ∀ x : V, e.coord ⟨x.val,h x.property⟩ ∈ D)
    (g : Cn n → ℂ) (hg : HolomorphicOn g D) :
    ∃ s : Scalars A.ring V, ∀ x : V, germ A.ring.obj V x.val x.property s =
      e.proj ⟨x.val,h x.property⟩ (ambientGerm g D.isOpen hg _ (inside x)) := by
  apply realize A
  intro x
  obtain ⟨W,k,t,m,r⟩ := e.sections D g hg ⟨x.val,h x.property⟩ (inside x)
  refine ⟨W ⊓ V,inf_le_right,A.ring.obj.map (homOfLE
    (show W ⊓ V ≤ W from inf_le_left)).op t,⟨m,x.property⟩,fun y => ?_⟩
  rw [germ_res_apply]
  exact (r ⟨y.val,y.property.1⟩).choose_spec

def unitPatch (e : AnalyticChart A.toLocalComplexSheaf n)
    (D : Opens (Cn n)) (hd : ∃ a r, (D : Set (Cn n)) = polydisc a r)
    (sub : D ≤ e.ambient) (V : Opens X) (h : V ≤ e.domain)
    (cut : ∀ z : e.domain, z.val ∈ V ↔ e.coord z ∈ D) :
    Patch A (O A) := by
  have ins (x : V) : e.coord ⟨x.val,h x.property⟩ ∈ D := (cut _).mp x.property
  let rep (a : Coeff D) := a.property.choose
  have hr (a : Coeff D) : HolomorphicOn (rep a) D := a.property.choose_spec.1
  let q (a : Coeff D) := (chartSection e D V h ins (rep a) (hr a)).choose
  refine ⟨n,e,D,hd,sub,V,h,cut,q,?_,1,fun _ => (1 : Scalars A.ring V),?_⟩
  · intro a g hg eq x
    refine (chartSection e D V h ins (rep a) (hr a)).choose_spec x |>.trans ?_
    apply congrArg (e.proj _)
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [D.isOpen.mem_nhds (ins x)] with z hz
    exact (a.property.choose_spec.2 ⟨z,hz⟩).trans (eq ⟨z,hz⟩).symm
  · intro W k t y hy
    refine ⟨W,le_rfl,hy,fun _ => t,?_⟩
    rw [Operations.rid]
    let a : Scalars A.ring W := t
    change (∑ _ : Fin 1, a * A.ring.obj.map (homOfLE k).op 1) = a
    simp

def constGerm (a : Cn n) (c : ℂ) := ambientGerm (fun _ => c) isOpen_univ
  ((holomorphicIff isOpen_univ).2 (by fun_prop)) a (Set.mem_univ _)

lemma partialHolo (c : MultiIndex n → ℂ) (t : Finset (MultiIndex n)) (D : Opens (Cn n)) :
    HolomorphicOn (partialSum c t) D := by
  apply (holomorphicIff D.isOpen).2
  unfold partialSum multiPow
  apply Differentiable.differentiableOn
  apply Differentiable.fun_sum
  intro α _
  apply (differentiable_const _).mul
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((differentiable_apply i).pow _).mul ih

lemma partialGerm (c : MultiIndex n → ℂ) (t : Finset (MultiIndex n)) (D : Opens (Cn n))
    (z : Cn n) (hz : z ∈ D) :
    ambientGerm (partialSum c t) D.isOpen (partialHolo c t D) z hz =
      ∑ α ∈ t, constGerm z (c α) * ∏ i, coord z i ^ α i := by
  have eq : partialSum c t = ∑ α ∈ t, (fun _ : Cn n => c α) *
      ∏ i, (fun z : Cn n => z i) ^ α i := by
    ext x
    simp [partialSum,multiPow,Finset.sum_apply,Finset.prod_apply]
  apply Subtype.ext
  change Germ.coeRingHom (𝓝 z) (partialSum c t) = (germRing z).subtype _
  rw [eq]
  simp only [map_sum,map_mul,map_prod,map_pow]
  rfl

def RepresentsTuple (F : Fin n → GlobalHolomorphic A)
    (e : AnalyticChart A.toLocalComplexSheaf n) :=
  ∀ (x : e.domain) (i : Fin n), e.proj x (coord (e.coord x) i) = globalGerm A (F i) x.val

lemma polynomialGerm (F : Fin n → GlobalHolomorphic A)
    (e : AnalyticChart A.toLocalComplexSheaf n) (r : RepresentsTuple F e)
    (c : MultiIndex n → ℂ) (t : Finset (MultiIndex n)) (D : Opens (Cn n))
    (x : e.domain) (hx : e.coord x ∈ D) :
    e.proj x (ambientGerm (partialSum c t) D.isOpen (partialHolo c t D) _ hx) =
      globalGerm A (evaluate F c t) x.val := by
  let := sectionsComm A
  let : CommRing (analyticStalk A.ring x.val) :=
    { (inferInstance : Ring (analyticStalk A.ring x.val)) with
      mul_comm := by
        intro a b
        obtain ⟨u,rfl⟩ := e.onto x a
        obtain ⟨v,rfl⟩ := e.onto x b
        rw [← map_mul,← map_mul,mul_comm] }
  have hc (z : ℂ) : e.proj x (constGerm (e.coord x) z) =
      globalGerm A (A.scalar ⊤ z) x.val := by
    refine (e.constants x z _ rfl).trans ?_
    unfold globalGerm
    rw [← A.natural (homOfLE (show e.domain ≤ ⊤ from le_top)) z,germ_res_apply]
  rw [partialGerm]
  simp only [evaluate,map_sum,map_mul,map_prod,map_pow,hc,r x]
  unfold globalGerm
  simp only [map_sum,map_mul,map_prod,map_pow]

def coefficient (D : Opens (Cn n)) (f : Cn n → ℂ) (hf : HolomorphicOn f D) : Coeff D :=
  ⟨⟨fun z => f z.val,(powerDifferentiable hf).continuousOn.domRestrict⟩,f,hf,fun _ => rfl⟩

lemma onPatch (F : Fin n → GlobalHolomorphic A)
    (e : AnalyticChart A.toLocalComplexSheaf n) (r : RepresentsTuple F e)
    (D : Opens (Cn n)) (hd : ∃ a b, (D : Set (Cn n)) = polydisc a b)
    (sub : D ≤ e.ambient) (V : Opens X) (h : V ≤ e.domain)
    (cut : ∀ z : e.domain, z.val ∈ V ↔ e.coord z ∈ D)
    (f : Cn n → ℂ) (hf : HolomorphicOn f D) (s : Scalars A.ring V)
    (rep : ∀ x : V, germ A.ring.obj V x.val x.property s =
      e.proj ⟨x.val,h x.property⟩ (ambientGerm f D.isOpen hf _ ((cut _).mp x.property)))
    (c : MultiIndex n → ℂ) (t : ℕ → Finset (MultiIndex n))
    (conv : ∀ L : Set (Cn n), IsCompact L → L ⊆ D →
      TendstoUniformlyOn (fun j => partialSum c (t j)) f atTop L) :
    letI : TopologicalSpace (Sections (O A) V) := (unitPatch e D hd sub V h cut).space
    Tendsto (fun j => restrict (O A) (show V ≤ ⊤ from le_top) (evaluate F c (t j)))
      atTop (𝓝 (s : Sections (O A) V)) := by
  let P := unitPatch e D hd sub V h cut
  let : TopologicalSpace (Sections (O A) V) := P.space
  have eq (g : Cn n → ℂ) (hg : HolomorphicOn g D) :
      P.lift (fun _ => coefficient D g hg) = P.q (coefficient D g hg) := by
    change (∑ _ : Fin 1, P.q (coefficient D g hg) * (1 : Scalars A.ring P.W)) = _
    simp
  have b : s = P.lift (fun _ => coefficient D f hf) := by
    rw [eq]
    apply section_ext A.ring
    intro x hx
    exact (rep ⟨x,hx⟩).trans
      (P.germs (coefficient D f hf) f hf (fun _ => rfl) ⟨x,hx⟩).symm
  have a (j : ℕ) : restrict (O A) (show V ≤ ⊤ from le_top) (evaluate F c (t j)) =
      P.lift (fun _ => coefficient D _ (partialHolo c (t j) D)) := by
    rw [eq]
    apply section_ext A.ring
    intro x hx
    refine Eq.trans (germ_res_apply A.ring.obj (homOfLE (show V ≤ ⊤ from le_top))
      x hx (evaluate F c (t j))) ?_
    exact (polynomialGerm F e r c (t j) D ⟨x,h hx⟩ ((cut _).mp hx)).symm.trans
      (P.germs (coefficient D _ (partialHolo c (t j) D)) _ (partialHolo c (t j) D)
        (fun _ => rfl) ⟨x,hx⟩).symm
  clear rep
  rw [b,funext a]
  apply patchConvergence
  intro i K hk
  have lim := conv _ (hk.image (continuous_subtype_val (p := fun z => z ∈ D)))
    (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  exact (lim.comp Subtype.val).mono (Set.subset_preimage_image _ _)


/-- Ambient lift with equality in the given chart quotients. -/
def Lifted {U : Opens X} (s : Scalars A.ring U) (W : Opens X)
    (F : Fin n → GlobalHolomorphic A) (f : Cn n → ℂ) (hf : HolomorphicOn f (disk n)) :=
  ∀ x ∈ W, ∃ e : AnalyticChart A.toLocalComplexSheaf n, x ∈ e.domain ∧
    e.domain ≤ W ∧ (e.ambient : Set _) ⊆ disk n ∧
    (∀ y, e.coord y = tupleValue A F y.val) ∧ RepresentsTuple F e ∧
    ∀ y : e.domain, ∀ k : y.val ∈ U, ∃ d : e.coord y ∈ disk n,
      germ A.ring.obj U y.val k s = e.proj y (ambientGerm f diskOpen hf _ d)

lemma liftedValue {U W : Opens X} {s : Scalars A.ring U}
    {F : Fin n → GlobalHolomorphic A} {f : Cn n → ℂ} {hf : HolomorphicOn f (disk n)}
    (lift : Lifted s W F f hf) (x : U) (hx : x.val ∈ W) :
    localValue A U s x = f (tupleValue A F x.val) := by
  obtain ⟨e,he,_,_,ec,_,hr⟩ := lift _ hx
  let y : e.domain := ⟨x.val,he⟩
  obtain ⟨d,r⟩ := hr y x.property
  obtain ⟨v,_,hv,hc,hu,_⟩ := (SpaceCharts.chartAlgebra e y).2
  let c := f (tupleValue A F x.val)
  have val : v (germ A.ring.obj U x.val x.property s) = c := by
    rw [r,hv]
    exact congrArg f (ec y)
  have sc : v (globalGerm A (A.scalar ⊤ c) x.val) = c := by
    unfold globalGerm
    rw [← germ_res_apply A.ring.obj (homOfLE (show e.domain ≤ ⊤ from le_top)) x.val he (A.scalar ⊤ c), A.natural]
    exact hc c
  let b := (A.cover x.val).choose_spec.choose
  let z : b.domain := ⟨x.val,(A.cover x.val).choose_spec.choose_spec⟩
  obtain ⟨w,_,hw,hd,ht,_⟩ := (SpaceCharts.chartAlgebra b z).2
  have sc' : w (globalGerm A (A.scalar ⊤ c) x.val) = c := by
    unfold globalGerm
    rw [← germ_res_apply A.ring.obj (homOfLE (show b.domain ≤ ⊤ from le_top)) x.val z.property (A.scalar ⊤ c), A.natural]
    exact hd c
  have eq := (ht _).mpr ((hu (germ A.ring.obj U x.val x.property s -
    globalGerm A (A.scalar ⊤ c) x.val)).mp (by rw [map_sub,val,sc,sub_self]))
  rw [map_sub,sc'] at eq
  exact (hw _).symm.trans ((congrArg w (b.onto z
    (germ A.ring.obj U x.val x.property s)).choose_spec).trans (sub_eq_zero.mp eq))

lemma liftedConvergence (matchTop : matchingType) (st : IsStein A)
    {U W : Opens X} {s : Scalars A.ring U}
    {F : Fin n → GlobalHolomorphic A} {f : Cn n → ℂ} {hf : HolomorphicOn f (disk n)}
    (lift : Lifted s W F f hf) (c : MultiIndex n → ℂ) (t : ℕ → Finset (MultiIndex n))
    (conv : ∀ L : Set (Cn n), IsCompact L → L ⊆ disk n →
        TendstoUniformlyOn (fun j => partialSum c (t j)) f atTop L)
    (G : Opens X) (gw : G ≤ W) (gu : G ≤ U) :
    letI := canonical A (O A) G
    Tendsto (fun j => restrict (O A) (show G ≤ ⊤ from le_top) (evaluate F c (t j))) atTop
      (𝓝 (restrict (O A) gu s)) := by
  apply localConvergence matchTop st
  intro x
  obtain ⟨e,he,_,ed,ec,r,hr⟩ := lift _ (gw x.property)
  let y : e.domain := ⟨x.val,he⟩
  obtain ⟨B,ob,eb⟩ := e.embedding.isInducing.isOpen_iff.mp
    (G.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  have by' : e.coord y ∈ B := show y ∈ e.coord ⁻¹' B from eb.symm ▸ x.property
  have openB := ob.inter e.ambient.isOpen
  obtain ⟨ρ,hρ,incl⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (openB.mem_nhds (show e.coord y ∈ B ∩ (e.ambient : Set _) from ⟨by',e.inside y⟩))
  let a : Polyradius n := ⟨fun _ => ρ,fun _ => hρ⟩
  let D : Opens (Cn n) := ⟨polydisc (e.coord y) a,SpaceCharts.discOpen _ _⟩
  have hd : ∃ z b, (D : Set (Cn n)) = polydisc z b := ⟨_,_,rfl⟩
  have inc : (D : Set _) ⊆ B ∩ (e.ambient : Set _) := by
    intro z hz
    apply incl
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg hρ.le).mpr fun i => (hz i).le
  have sub : D ≤ e.ambient := fun _ hz => (inc hz).2
  have dd : (D : Set _) ⊆ disk n := fun _ hz => ed (sub hz)
  have ct : Continuous (tupleValue A F) := continuous_pi fun i => cont (F i)
  let V : Opens X := e.domain ⊓ ⟨_,D.isOpen.preimage ct⟩
  have cut (z : e.domain) : z.val ∈ V ↔ e.coord z ∈ D := by
    rw [ec]
    exact ⟨fun h => h.2,fun h => ⟨z.property,h⟩⟩
  have vg : V ≤ G := by
    intro z hz
    let u : e.domain := ⟨z,hz.1⟩
    change u ∈ Subtype.val ⁻¹' (G : Set X)
    rw [← eb]
    exact (inc ((cut u).mp hz)).1
  let P := unitPatch e D hd sub V inf_le_left cut
  have xv : x.val ∈ V := (cut y).mpr (fun i => by simp [a,hρ])
  refine ⟨⟨P,vg⟩,xv,?_⟩
  have hD := (holomorphicIff D.isOpen).2 ((powerDifferentiable hf).mono dd)
  have lim := onPatch F e r D hd sub V inf_le_left cut f hD
    (restrict (O A) (vg.trans gu) s) (by
      intro z
      refine Eq.trans (germ_res_apply A.ring.obj (homOfLE (vg.trans gu)) z.val z.property s) ?_
      exact (hr ⟨z.val,z.property.1⟩ (gu (vg z.property))).choose_spec)
    c t (fun L hl ld => conv L hl (ld.trans dd))
  change @Tendsto _ _ (fun j => restrict (O A) vg (restrict (O A) le_top
    (evaluate F c (t j)))) atTop (@nhds _ P.space (restrict (O A) vg (restrict (O A) gu s)))
  simp only [Operations.rr]
  exact lim

namespace Ball
open SpaceCharts.Model

def data (n : ℕ) : Data n 0 := ⟨⟨disk n,diskOpen⟩,Fin.elim0,fun i => Fin.elim0 i⟩
abbrev Y (n : ℕ) := Z (data n)
abbrev B (n : ℕ) := space (data n)
abbrev E (n : ℕ) : AnalyticChart (B n).toLocalComplexSheaf n := chart (data n)
abbrev pt (z : Cn n) (h : z ∈ disk n) : Y n := ⟨z,h,fun i => Fin.elim0 i⟩

lemma coordinates (n : ℕ) : ∃ F : Fin n → GlobalHolomorphic (B n),
    RepresentsTuple F (E n) ∧ ∀ i (x : Y n), globalValue (B n) (F i) x = x.val i := by
  let D : Opens (Cn n) := ⟨disk n,diskOpen⟩
  have hg (i : Fin n) : HolomorphicOn (fun z : Cn n => z i) D :=
    (holomorphicIff D.isOpen).2 (differentiable_apply i).differentiableOn
  choose F hF using fun i => chartSection (A := B n) (E n) D ⊤ le_rfl
    (fun x => x.val.property.1) _ (hg i)
  refine ⟨F,fun x i => (hF i x).symm,fun i x => ?_⟩
  exact Polyhedron.value (A := B n) (E n) ⟨x,trivial⟩ (F i)
    (coord x.val i) (hF i ⟨x,trivial⟩).symm

lemma stein (n : ℕ) : IsStein (B n) := by
  obtain ⟨F,hF,hv⟩ := coordinates n
  refine ⟨inferInstance,inferInstance,?_,?_,fun x =>
    ⟨n,E n,trivial,F,fun y i => ⟨coord _ i,rfl,hF y i⟩⟩⟩
  · intro K hk
    rcases K.eq_empty_or_nonempty with e|ne
    · subst K
      simp [ComplexSpace.holomorphicHull]
    let r := fun i => sSup ((fun x : Y n => ‖globalValue (B n) (F i) x‖) '' K)
    have lt (i) : r i < 1 := by
      obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn ne (cont (F i)).norm.continuousOn
      apply lt_of_le_of_lt (csSup_le (ne.image _) (by rintro _ ⟨y,hy,rfl⟩; exact hm hy))
      change ‖globalValue (B n) (F i) x‖ < 1
      rw [hv]
      exact x.property.1 i
    let L : Set (Cn n) := Set.univ.pi fun i => Metric.closedBall (0 : ℂ) (r i)
    have cl : IsCompact L := isCompact_univ_pi fun i => isCompact_closedBall _ _
    have sub : L ⊆ Set.range (Subtype.val : Y n → Cn n) := by
      intro z hz
      exact ⟨pt z (fun i => lt_of_le_of_lt (by simpa using
        (Metric.mem_closedBall.mp (hz i trivial))) (lt i)),rfl⟩
    have cc := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' cl sub
    apply cc.of_isClosed_subset
    · simp only [ComplexSpace.holomorphicHull,ne,true_and,Set.ofPred_forall]
      exact isClosed_iInter fun s => isClosed_le (cont s).norm continuous_const
    · intro x hx i _
      rw [Metric.mem_closedBall,dist_zero_right,← hv]
      exact hx.2 (F i)
  · intro x y h
    by_contra! a
    apply h
    exact Subtype.ext (funext fun i => (hv i x).symm.trans ((a (F i)).trans (hv i y)))

end Ball

/-- Sections of the embedded open on ambient opens, keeping the original
structure sheaf without changing the underlying space of its sections. -/
structure Trace (X Y : TopCat.{0}) where
  cut : Opens Y →o Opens X
  inter : ∀ U V, cut (U ⊓ V) = cut U ⊓ cut V
  cover : ∀ {ι : Type} (U : ι → Opens Y), cut (iSup U) ≤ ⨆ i, cut (U i)

namespace Trace
variable {Y : TopCat.{0}} (T : Trace X Y) (R : Rings X)

def sheaf : Rings Y := by
  let P : Y.Presheaf RingCat := T.cut.monotone.functor.op ⋙ R.obj
  refine ⟨P,(TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing P).mpr ?_⟩
  intro ι U s hs
  have compat : IsCompatible R.obj (fun i => T.cut (U i)) s := by
    intro i j
    have h := hs i j
    apply section_ext R
    intro x hx
    have k : x ∈ T.cut (U i ⊓ U j) := by rw [T.inter]; exact hx
    let d := homOfLE (T.cut.monotone (inf_le_left : U i ⊓ U j ≤ U i))
    let e := homOfLE (T.cut.monotone (inf_le_right : U i ⊓ U j ≤ U j))
    change R.obj.map d.op (s i) = R.obj.map e.op (s j) at h
    have a := congrArg (fun t => germ R.obj _ x k t) h
    rw [germ_res_apply,germ_res_apply] at a ⊢
    exact a
  exact TopCat.Sheaf.existsUnique_gluing' R (fun i => T.cut (U i)) _
    (fun i => homOfLE (T.cut.monotone (le_iSup U i))) (T.cover U) s compat

end Trace

open ProperImmersion Operations CategoryTheory.Limits

lemma extendQuotient (ext : Expected.quotientExtension) {Y : TopCat.{0}} (C : ComplexSpace Y)
    (st : IsStein C) {Q : Rings Y} (q : C.ring ⟶ Q)
    (sur : IsLocallySurjective q.hom) (gen : ∀ y, KernelFamily q y)
    (s : Scalars Q ⊤) : ∃ t : GlobalHolomorphic C, q.hom.app (op ⊤) t = s := by
  let p := linear q
  have me : modEpi p := by
    apply (locally_surjective_iff_surjective_on_stalks _).mp
    apply (isLocallySurjective_iff _).mpr
    intro U a x hx
    obtain ⟨V,h,⟨b,hb⟩,hv⟩ := (isLocallySurjective_iff _).mp sur U a x hx
    exact ⟨V,h,⟨b,(linear_apply q V b).trans hb⟩,hv⟩
  have ep : Epi p := by
    have : Epi ((SheafOfModules.toSheaf C.ring).map p) :=
      (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
        ((locally_surjective_iff_surjective_on_stalks _).mpr me)
    exact (SheafOfModules.toSheaf C.ring).epi_of_epi_map this
  let S := ShortComplex.kernelSequence p
  have se : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p) (by dsimp [S,ShortComplex.kernelSequence]; infer_instance) ep
  have g := Oka.okaSpace C
  have fg : locallyFG (kernel p) := by
    intro y
    obtain ⟨V,hy,n,a,ha,hg⟩ := gen y
    let i := kernel.ι p
    choose t ht using fun j => Operations.pre S se.exact (a j) ((linear_apply q V _).trans (ha j))
    refine ⟨V,hy,n,t,?_⟩
    intro W k b z hz
    obtain ⟨D,l,hd,r,hr⟩ := hg W k (act i W b)
      ((linear_apply q W _).symm.trans (vanish S b)) z hz
    refine ⟨D,l,hd,r,Operations.inj i D ?_⟩
    rw [amap,show (fun j => act i V (t j)) = a from funext ht,nat]
    exact hr
  obtain ⟨t,ht⟩ := ext C st p g (Operations.quotient S se fg g) me s
  exact ⟨t,(linear_apply q ⊤ t).symm.trans ht⟩

namespace Ball
abbrev R (n : ℕ) := (B n).ring
abbrev point (z : Y n) : (E n).domain := ⟨z,trivial⟩

def iso (z : Y n) : germRing z.val ≃+* analyticStalk (R n) z :=
  RingEquiv.ofBijective ((E n).proj (point z)) (by
    refine ⟨?_,(E n).onto _⟩
    intro a b h
    have u := ((E n).kernel (point z) (a-b)).mp ((map_sub ((E n).proj (point z)) a b).trans (sub_eq_zero.mpr h))
    have e : (E n).count = 0 := rfl
    have w : ∀ (p : Fin (E n).count → ↥(germRing ((E n).coord (point z)))), Ideal.span (Set.range p) = ⊥ := by
      intro p
      have : IsEmpty (Fin (E n).count) := by rw [e]; infer_instance
      simp
    rw [w] at u
    exact sub_eq_zero.mp u)

def read (U : Opens (Y n)) (z : Y n) (h : z ∈ U) : Scalars (R n) U →+* germRing z.val :=
  (iso z).symm.toRingHom.comp (germ (R n).obj U z h).hom

lemma read_res {U V : Opens (Y n)} (l : V ≤ U) (a : Scalars (R n) U)
    (z : Y n) (h : z ∈ V) : read V z h ((R n).obj.map (homOfLE l).op a) =
      read U z (l h) a :=
  congrArg (iso z).symm (germ_res_apply (R n).obj (homOfLE l) z h a)

abbrev emb (n : ℕ) : Y n → Cn n := Subtype.val

lemma opened (n : ℕ) : IsOpenEmbedding (emb n) := by
  apply IsOpen.isOpenEmbedding_subtypeVal
  convert (diskOpen (n := n)) using 1
  ext z
  exact ⟨fun h => h.1,fun h => ⟨h,fun i => Fin.elim0 i⟩⟩

def domain (U : Opens (Y n)) : Opens (Cn n) :=
  ⟨emb n '' (U : Set _),(opened n).isOpenMap _ U.isOpen⟩

lemma existsFunction (U : Opens (Y n)) (a : Scalars (R n) U) :
    ∃ f : Cn n → ℂ, HolomorphicOn f (domain U) ∧
      ∀ (z : Y n) (h : z ∈ U), (read U z h a).val = (f : Germ (𝓝 z.val) ℂ) := by
  classical
  let f := fun z : Cn n => if h : z ∈ disk n then
    if k : pt z h ∈ U then germValue z (read U _ k a) else 0 else 0
  have loc (z : Y n) (h : z ∈ U) : DifferentiableAt ℂ f z.val ∧
      (read U z h a).val = (f : Germ (𝓝 z.val) ℂ) := by
    obtain ⟨V,g,hg,W,_,i,m,r⟩ := SpaceCharts.sectionExtension (E n) (point z) U h a
    have rg (y : W) : ∃ b : y.val.val ∈ V,
        read U y.val (i y.property) a = ambientGerm g V.isOpen hg _ b := by
      obtain ⟨b,hb⟩ := r y
      exact ⟨b,(iso _).symm_apply_eq.mpr hb⟩
    have eq : f =ᶠ[𝓝 z.val] g := by
      filter_upwards [(domain W).isOpen.mem_nhds
        (show z.val ∈ domain W from ⟨z,m,rfl⟩)] with w hw
      obtain ⟨y,hy,rfl⟩ := hw
      obtain ⟨b,hb⟩ := rg ⟨y,hy⟩
      unfold f
      rw [dite_eq_left (show emb n y ∈ disk n from y.property.1),dite_eq_left (show pt (emb n y) y.property.1 ∈ U from i hy)]
      exact congrArg (germValue y.val) hb
    obtain ⟨b,hb⟩ := rg ⟨z,m⟩
    exact ⟨((powerDifferentiable hg).differentiableAt (V.isOpen.mem_nhds b)).congr_of_eventuallyEq eq,
      (congrArg Subtype.val hb).trans (Germ.coe_eq.mpr eq.symm)⟩
  refine ⟨f,(holomorphicIff (domain U).isOpen).2 ?_,fun z h => (loc z h).2⟩
  rintro _ ⟨z,h,rfl⟩
  exact (loc z h).1.differentiableWithinAt

end Ball
open Ball

lemma readFunction {U : Opens (Y n)} {D : Opens (Cn n)}
    (incl : ∀ z ∈ U, emb n z ∈ D) (g : Cn n → ℂ) (hg : HolomorphicOn g D) :
    ∃ s : Scalars (R n) U, ∀ z : U, read U z.val z.property s =
      ambientGerm g D.isOpen hg _ (incl _ z.property) := by
  obtain ⟨s,hs⟩ := chartSection (A := B n) (E n) D U le_top
    (fun z => incl _ z.property) g hg
  exact ⟨s,fun z => (iso _).symm_apply_eq.mpr (hs z)⟩

lemma readSurj (z : Y n) (a : germRing z.val) :
    ∃ (U : Opens (Y n)) (h : z ∈ U) (s : Scalars (R n) U), read U z h s = a := by
  obtain ⟨U,h,s,hs⟩ := exists_germ_eq (R n).obj (iso z a)
  exact ⟨U,h,s,(iso z).symm_apply_eq.mpr hs⟩

lemma readInj (U : Opens (Y n)) (a b : Scalars (R n) U)
    (h : ∀ z : U, read U z.val z.property a = read U z.val z.property b) : a = b :=
  section_ext (R n) U a b fun z hz => (iso z).symm.injective (h ⟨z,hz⟩)

/-- The images of coordinates and constants determine a quotient of an
analytic local ring. Compare modulo successive powers and use Krull separation. -/
lemma projection_unique {S : Type} [Ring S] [IsLocalRing S] (z : Cn n)
    (p q : germRing z →+* S) (onto : Function.Surjective q)
    (hc : ∀ c, p (constGerm z c) = q (constGerm z c))
    (hv : ∀ i, p (coord z i) = q (coord z i)) : p = q := by
  let P := p.comp (translateGerm 0 z)
  let Q := q.comp (translateGerm 0 z)
  have sur : Function.Surjective Q := onto.comp (SpaceCharts.translate_onto _ _)
  let : CommRing S := { (inferInstance : Ring S) with
    mul_comm := by
      intro x y
      obtain ⟨a,rfl⟩ := sur x
      obtain ⟨b,rfl⟩ := sur y
      rw [← map_mul,← map_mul,mul_comm] }
  let := (isNoetherianRing_iff_ideal_fg (Rn n)).2 (germNoetherian n)
  let := isNoetherianRing_of_surjective _ S Q sur
  have cg (c : ℂ) : P (constGerm 0 c) = Q (constGerm 0 c) := hc c
  have var (i : Fin n) : P (coordinateGerm i) = Q (coordinateGerm i) := by
    have eq : translateGerm 0 z (coordinateGerm i) = coord z i - constGerm z (z i) := by
      apply Subtype.ext
      exact Germ.coe_eq.mpr (show (fun w => (w-z+0) i) =ᶠ[𝓝 z] fun w => w i - z i from
        Eventually.of_forall fun w => by simp)
    simp only [P,Q,RingHom.comp_apply,eq,map_sub,hv,hc]
  let I := IsLocalRing.maximalIdeal S
  have small (i : Fin n) : Q (coordinateGerm i) ∈ I := by
    let := IsLocalHom.of_surjective Q sur
    exact fun u => (germUnit _).mp (isUnit_of_map_unit Q _ u) rfl
  have near (k : ℕ) (g : Rn n) : P g - Q g ∈ I ^ k := by
    induction k generalizing g with
    | zero => simp
    | succ k ih =>
      let b := constGerm (0 : Cn n) (germValue 0 g)
      have zero : g-b ∈ Ideal.span (Set.range (@coordinateGerm n)) := by
        rw [← germCoordinates,RingHom.mem_ker,map_sub]
        exact sub_self _
      obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp zero
      have eq := sub_add_cancel g b
      rw [← ha] at eq
      rw [← eq,map_add,map_add,show P b = Q b from cg _,add_sub_add_right_eq_sub,
        map_sum,map_sum,← Finset.sum_sub_distrib,pow_succ]
      apply Ideal.sum_mem
      intro i _
      rw [map_mul,map_mul,var,← sub_mul]
      exact Ideal.mul_mem_mul (ih _) (small i)
  apply RingHom.ext
  intro a
  obtain ⟨g,rfl⟩ := SpaceCharts.translate_onto 0 z a
  apply sub_eq_zero.mp
  have mem : P g - Q g ∈ ⨅ k : ℕ, I ^ k := (Submodule.mem_iInf _).mpr fun k => near k g
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing I (IsLocalRing.maximalIdeal.isMaximal S).ne_top] at mem
  exact mem


structure EmbeddingData {X : TopCat.{0}} (A : ComplexSpace X) (W : Opens X)
    (F : Fin n → GlobalHolomorphic A) where
  j : W → Y n
  val : ∀ x, (j x).val = tupleValue A F x.val
  closed : IsClosedEmbedding j
  charts : ∀ x ∈ W, ∃ e : AnalyticChart A.toLocalComplexSheaf n, x ∈ e.domain ∧
    (e.ambient : Set _) ⊆ disk n ∧
    (e.domain : Set X) = (W : Set X) ∩ tupleValue A F ⁻¹' (e.ambient : Set _) ∧
    (∀ y, e.coord y = tupleValue A F y.val) ∧ RepresentsTuple F e

namespace EmbeddingData
variable {W : Opens X} {F : Fin n → GlobalHolomorphic A} (M : EmbeddingData A W F)

lemma ofEmbedding (h : PolydiskEmbedding A F W) : Nonempty (EmbeddingData A W F) := by
  obtain ⟨j,hj,cj,_,charts⟩ := h
  let J := fun x : W => pt (j x).val (j x).property
  let d : disk n ≃ₜ Y n := {
    toFun := fun z => pt z.val z.property
    invFun := fun z => ⟨z.val,z.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }
  refine ⟨J,hj,d.isClosedEmbedding.comp cj,fun x hx => ?_⟩
  obtain ⟨e,m,a,b,c,r⟩ := charts x hx
  refine ⟨e,m,a,b,c,fun y i => ?_⟩
  obtain ⟨g,hg,eq⟩ := r y i
  exact (congrArg (e.proj y) (show coord _ i = g from Subtype.ext hg.symm)).trans eq

def Fits (x : X) (z : Cn n) (p : germRing z →+* analyticStalk A.ring x) : Prop :=
  Function.Surjective p ∧ (∀ c, p (constGerm z c) = globalGerm A (A.scalar ⊤ c) x) ∧
  (∀ i, p (coord z i) = globalGerm A (F i) x)

lemma fitted (e : AnalyticChart A.toLocalComplexSheaf n) (r : RepresentsTuple F e)
    (y : e.domain) : Fits (F := F) y.val (e.coord y) (e.proj y) := by
  refine ⟨e.onto y,fun c => (e.constants y c _ rfl).trans ?_,r y⟩
  unfold globalGerm
  rw [← A.natural (homOfLE (show e.domain ≤ ⊤ from le_top)) c,germ_res_apply]

lemma existsProj (x : W) : ∃ p, Fits (F := F) x.val (M.j x).val p := by
  obtain ⟨e,m,_,_,ec,r⟩ := M.charts x.val x.property
  rw [M.val,← show e.coord ⟨x.val,m⟩ = tupleValue A F x.val from ec _]
  exact ⟨_,fitted e r _⟩

def proj (x : W) := (M.existsProj x).choose

lemma agrees (x : W) (e : AnalyticChart A.toLocalComplexSheaf n)
    (r : RepresentsTuple F e) (m : x.val ∈ e.domain)
    (eq : (M.j x).val = e.coord ⟨x.val,m⟩)
    (a : germRing (M.j x).val) (b : germRing (e.coord ⟨x.val,m⟩))
    (g : Cn n → ℂ) (ha : a.val = (g : Germ (𝓝 (M.j x).val) ℂ))
    (hb : b.val = (g : Germ (𝓝 (e.coord ⟨x.val,m⟩)) ℂ)) :
    M.proj x a = e.proj ⟨x.val,m⟩ b := by
  let := A.localRing x.val
  suffices ∀ (z : Cn n) (p : germRing z →+* analyticStalk A.ring x.val),
      Fits (F := F) x.val z p → z = e.coord ⟨x.val,m⟩ →
      ∀ a : germRing z, a.val = (g : Germ (𝓝 z) ℂ) → p a = e.proj ⟨x.val,m⟩ b from
    this _ _ (M.existsProj x).choose_spec eq a ha
  rintro z p hp rfl a ha
  have hq := fitted e r ⟨x.val,m⟩
  have E := projection_unique _ p _ hq.1 (fun c => (hp.2.1 c).trans (hq.2.1 c).symm)
    (fun i => (hp.2.2 i).trans (hq.2.2 i).symm)
  rw [E,show a = b from Subtype.ext (ha.trans hb.symm)]

def trace : Trace X (Y n) where
  cut := {
    toFun := fun U => ⟨Subtype.val '' (M.j ⁻¹' (U : Set _)),
      W.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage M.closed.continuous)⟩
    monotone' := fun _ _ h => Set.image_mono (Set.preimage_mono h) }
  inter := by
    intro D U
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hy.1,rfl⟩,y,hy.2,rfl⟩
    · rintro ⟨⟨a,ha,rfl⟩,⟨b,hb,eq⟩⟩
      obtain rfl : b = a := Subtype.ext eq
      exact ⟨b,⟨ha,hb⟩,rfl⟩
  cover := by
    rintro ι U _ ⟨x,h,rfl⟩
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show M.j x ∈ iSup U from h)
    exact Opens.mem_iSup.mpr ⟨i,x,hi,rfl⟩

abbrev T (U : Opens (Y n)) := M.trace.cut U
lemma mem {U : Opens (Y n)} {x : X} (h : x ∈ M.T U) : x ∈ W := by
  obtain ⟨y,_,rfl⟩ := h
  exact y.property

lemma image {U : Opens (Y n)} {x : X} (h : x ∈ M.T U) : M.j ⟨x,M.mem h⟩ ∈ U := by
  obtain ⟨y,hy,rfl⟩ := h
  exact hy

def atStalk (U : Opens (Y n)) (x : M.T U) : Scalars (R n) U →+* analyticStalk A.ring x.val :=
  (M.proj ⟨x.val,M.mem x.property⟩).comp (read U _ (M.image x.property))

lemma acts (U : Opens (Y n)) (a : Scalars (R n) U) :
    ∃ t : Scalars A.ring (M.T U), ∀ x : M.T U,
      germ A.ring.obj (M.T U) x.val x.property t = M.atStalk U x a := by
  obtain ⟨f,hf,ef⟩ := existsFunction U a
  refine realize A (M.T U) (fun x => M.atStalk U x a) ?_
  intro x
  obtain ⟨e,m,_,_,ec,r⟩ := M.charts x.val (M.mem x.property)
  let V := e.domain ⊓ M.T U
  have ins (y : V) : e.coord ⟨y.val,y.property.1⟩ ∈ domain U :=
    ⟨⟨y.val,M.mem y.property.2⟩ |> M.j,M.image y.property.2,(M.val _).trans (ec ⟨y.val,y.property.1⟩).symm⟩
  obtain ⟨s,hs⟩ := chartSection e (domain U) V inf_le_left ins f hf
  refine ⟨V,inf_le_right,s,⟨m,x.property⟩,fun y => (hs y).trans ?_⟩
  exact (M.agrees ⟨y.val,M.mem y.property.2⟩ e r y.property.1
    ((M.val _).trans (ec ⟨y.val,y.property.1⟩).symm) (read U _ (M.image y.property.2) a)
    (ambientGerm f (domain U).isOpen hf _ (ins y)) f (ef _ (M.image y.property.2)) rfl).symm

def app (U : Opens (Y n)) : Scalars (R n) U →+* Scalars A.ring (M.T U) where
  toFun a := (M.acts U a).choose
  map_zero' := by
    apply section_ext A.ring
    intro x hx
    exact ((M.acts U 0).choose_spec ⟨x,hx⟩).trans
      ((map_zero _).trans (map_zero (germ A.ring.obj (M.T U) x hx).hom).symm)
  map_one' := by
    apply section_ext A.ring
    intro x hx
    exact ((M.acts U 1).choose_spec ⟨x,hx⟩).trans
      ((map_one _).trans (map_one (germ A.ring.obj (M.T U) x hx).hom).symm)
  map_add' a b := by
    apply section_ext A.ring
    intro x hx
    refine ((M.acts U _).choose_spec ⟨x,hx⟩).trans ?_
    rw [map_add,map_add,(M.acts U a).choose_spec ⟨x,hx⟩,(M.acts U b).choose_spec ⟨x,hx⟩]
  map_mul' a b := by
    apply section_ext A.ring
    intro x hx
    refine ((M.acts U _).choose_spec ⟨x,hx⟩).trans ?_
    rw [map_mul,map_mul,(M.acts U a).choose_spec ⟨x,hx⟩,(M.acts U b).choose_spec ⟨x,hx⟩]

lemma app_germ (U : Opens (Y n)) (a : Scalars (R n) U) (x : X) (hx : x ∈ M.T U) :
    germ A.ring.obj (M.T U) x hx (M.app U a) =
      M.proj ⟨x,M.mem hx⟩ (read U _ (M.image hx) a) := (M.acts U a).choose_spec ⟨x,hx⟩

def quotientMap : R n ⟶ M.trace.sheaf A.ring :=
  ⟨{ app := fun U => RingCat.ofHom (M.app U.unop)
     naturality := by
       intro U V i
       ext a
       let h := i.unop.le
       change M.app V.unop ((R n).obj.map i a) =
          A.ring.obj.map (homOfLE (M.trace.cut.monotone h)).op (M.app U.unop a)
       apply section_ext A.ring
       intro x hx
       rw [germ_res_apply,M.app_germ,M.app_germ]
       exact congrArg (M.proj _) (read_res h a _ (M.image hx)) }⟩


lemma localSurj : IsLocallySurjective M.quotientMap.hom := by
  apply (isLocallySurjective_iff _).mpr
  intro U s z hz
  change Scalars A.ring (M.T U) at s
  by_cases h : z ∈ Set.range M.j
  · obtain ⟨x,rfl⟩ := h
    have hx : x.val ∈ M.T U := ⟨x,hz,rfl⟩
    obtain ⟨b,hb⟩ := (M.existsProj x).choose_spec.1 (germ A.ring.obj _ _ hx s)
    obtain ⟨V,hv,t,ht⟩ := readSurj (M.j x) b
    have xv : x.val ∈ M.T V := ⟨x,hv,rfl⟩
    have he : germ A.ring.obj _ _ xv (M.app V t) = germ A.ring.obj _ _ hx s := by
      rw [M.app_germ]
      exact (congrArg (M.proj x) ht).trans hb
    obtain ⟨L,m,i,k,eq⟩ := germ_eq A.ring.obj _ xv hx _ _ he
    obtain ⟨B,oB,eB⟩ := M.closed.isEmbedding.isInducing.isOpen_iff.mp
      (L.isOpen.preimage (continuous_subtype_val (p := fun x => x ∈ W)))
    let D := V ⊓ U ⊓ (⟨B,oB⟩ : Opens (Y n))
    have xd : M.j x ∈ D := ⟨⟨hv,hz⟩,show x ∈ M.j ⁻¹' B from eB.symm ▸ m⟩
    have l : M.T D ≤ L := by
      rintro _ ⟨y,hy,rfl⟩
      exact show y ∈ Subtype.val ⁻¹' (L : Set X) from eB ▸ (show y ∈ M.j ⁻¹' B from hy.2)
    have dv : D ≤ V := inf_le_left.trans inf_le_left
    have du : D ≤ U := inf_le_left.trans inf_le_right
    refine ⟨D,du,⟨(R n).obj.map (homOfLE dv).op t,?_⟩,xd⟩
    change M.app D _ = A.ring.obj.map (homOfLE (M.trace.cut.monotone du)).op s
    apply section_ext A.ring
    intro y hy
    rw [M.app_germ,germ_res_apply,read_res]
    exact (M.app_germ V t y (i.le (l hy))).symm.trans
      (germ_ext A.ring.obj L (l hy) i k eq)
  · let D := U ⊓ (⟨_,M.closed.isClosed_range.isOpen_compl⟩ : Opens (Y n))
    refine ⟨D,inf_le_left,⟨0,?_⟩,hz,h⟩
    apply section_ext A.ring (M.T D)
    rintro _ ⟨y,hy,rfl⟩
    exact (hy.2 ⟨y,rfl⟩).elim

lemma localSpan {V U : Opens (Y n)} {m : ℕ} (s : Fin m → Scalars (R n) V)
    (k : U ≤ V) (a : Scalars (R n) U) (z : Y n) (hz : z ∈ U)
    (mem : read U z hz a ∈ Ideal.span (Set.range fun i => read V z (k hz) (s i))) :
    ∃ (D : Opens (Y n)) (l : D ≤ U), z ∈ D ∧ ∃ b,
      familyMap (reg (R n)) s (l.trans k) b = restrict (reg (R n)) l a := by
  obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp mem
  choose L h t ht using fun i => readSurj z (c i)
  let P := U ⊓ ⨅ i, L i
  have p : P ≤ U := inf_le_left
  have r (i) : P ≤ L i := inf_le_right.trans (iInf_le _ i)
  have zp : z ∈ P := ⟨hz,by rw [Opens.coe_iInf,Set.mem_iInter]; exact h⟩
  let b := fun i => (R n).obj.map (homOfLE (r i)).op (t i)
  let w : Scalars (R n) P := familyMap (reg (R n)) s (p.trans k) b
  have e : read P z zp w = read U z hz a := by
    change read P z zp (∑ i, b i * (R n).obj.map (homOfLE (p.trans k)).op (s i)) = _
    rw [map_sum,← hc]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul]
    exact congrArg₂ (· * ·) ((read_res (r i) (t i) z zp).trans (ht i))
      (read_res (p.trans k) (s i) z zp)
  obtain ⟨D,hd,i,j,eq⟩ := germ_eq (R n).obj z zp hz w a ((iso z).symm.injective e)
  refine ⟨D,j.le,hd,restrictTuple (R n) i.le b,?_⟩
  exact (familyMap_restrict (reg (R n)) s (p.trans k) i.le b).symm.trans eq

lemma unitAt {z : Cn n} (a : germRing z) (h : germValue z a ≠ 0) : IsUnit a := by
  have u := (germUnit (translateGerm z 0 a)).mpr (by rw [SpaceCharts.value_translate]; exact h)
  simpa only [SpaceCharts.translate_cancel] using u.map (translateGerm 0 z)

lemma kerChart (e : AnalyticChart A.toLocalComplexSheaf n)
    (dom : (e.domain : Set X) = (W : Set X) ∩ tupleValue A F ⁻¹' (e.ambient : Set _))
    (ec : ∀ y, e.coord y = tupleValue A F y.val) (r : RepresentsTuple F e)
    (z : Y n) (hz : z.val ∈ e.ambient) : KernelFamily M.quotientMap z := by
  let V : Opens (Y n) := ⟨emb n ⁻¹' (e.ambient : Set _),
    e.ambient.isOpen.preimage (opened n).continuous⟩
  choose s hs using fun i => readFunction (U := V) (D := e.ambient)
    (fun _ h => h) (e.eqn i) (e.holo i)
  refine ⟨V,hz,e.count,s,?_,?_⟩
  · intro i
    change M.app V (s i) = 0
    apply section_ext A.ring
    intro x hx
    have m : x ∈ e.domain := by
      change x ∈ (e.domain : Set X)
      rw [dom]
      exact ⟨M.mem hx,show tupleValue A F x ∈ e.ambient from
        M.val ⟨x,M.mem hx⟩ ▸ (show (M.j ⟨x,M.mem hx⟩).val ∈ e.ambient from M.image hx)⟩
    let y : e.domain := ⟨x,m⟩
    rw [M.app_germ,map_zero,hs i ⟨_,M.image hx⟩]
    refine (M.agrees ⟨x,M.mem hx⟩ e r m ((M.val _).trans (ec y).symm) _
      (ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) _ (e.inside y)) (e.eqn i) rfl rfl).trans ?_
    exact (e.kernel y _).mpr (Ideal.subset_span ⟨i,rfl⟩)
  · intro U k a ha w hw
    apply localSpan s k a w hw
    by_cases van : ∀ i, e.eqn i w.val = 0
    · obtain ⟨y,ey⟩ := show w.val ∈ Set.range e.coord from e.image.symm ▸
        (show w.val ∈ {u | u ∈ e.ambient ∧ ∀ i, e.eqn i u = 0} from ⟨k hw,van⟩)
      have dw : e.coord y ∈ disk n := ey.symm ▸ (show w.val ∈ disk n from w.property.1)
      have ew : w = pt (e.coord y) dw := Subtype.ext ey.symm
      subst w
      have yw : y.val ∈ W := (show y.val ∈ (W : Set X) ∩ tupleValue A F ⁻¹'
        (e.ambient : Set _) from dom ▸ y.property).1
      let x : W := ⟨y.val,yw⟩
      have ex : M.j x = pt (e.coord y) dw := Subtype.ext ((M.val x).trans (ec y).symm)
      have xu : x.val ∈ M.T U := ⟨x,show M.j x ∈ U from ex.symm ▸ hw,rfl⟩
      change M.app U a = 0 at ha
      have zero := (M.app_germ U a x.val xu).symm.trans
        (show germ A.ring.obj (M.T U) x.val xu (M.app U a) = 0 by rw [ha,map_zero])
      obtain ⟨g,hg,eg⟩ := existsFunction U a
      have b := M.agrees x e r y.property ((M.val x).trans (ec y).symm)
        (read U _ (M.image xu) a) (read U _ hw a) g (eg _ _) (eg _ _)
      have mem := (e.kernel y _).mp (b.symm.trans zero)
      have he : (fun i => read V (pt (e.coord y) dw) (k hw) (s i)) =
          fun i => ambientGerm (e.eqn i) e.ambient.isOpen (e.holo i) _ (e.inside y) :=
        funext fun i => hs i ⟨_,k hw⟩
      rw [he]
      exact mem
    · obtain ⟨i,hi⟩ := not_forall.mp van
      have u := unitAt (read V w (k hw) (s i)) (by
        rw [hs i ⟨w,k hw⟩]
        exact hi)
      let I := Ideal.span (Set.range fun j => read V w (k hw) (s j))
      have hi : read V w (k hw) (s i) ∈ I := Ideal.subset_span ⟨i,rfl⟩
      change read U w hw a ∈ I
      rw [Ideal.eq_top_of_isUnit_mem I hi u]
      exact Submodule.mem_top


lemma kernelFamily (z : Y n) : KernelFamily M.quotientMap z := by
  by_cases h : z ∈ Set.range M.j
  · obtain ⟨x,rfl⟩ := h
    obtain ⟨e,m,_,dom,ec,r⟩ := M.charts x.val x.property
    apply M.kerChart e dom ec r
    rw [M.val,← show e.coord ⟨x.val,m⟩ = tupleValue A F x.val from ec _]
    exact e.inside _
  · let V : Opens (Y n) := ⟨_,M.closed.isClosed_range.isOpen_compl⟩
    refine ⟨V,h,1,fun _ => 1,?_,?_⟩
    · intro i
      apply section_ext A.ring (M.T V)
      rintro _ ⟨y,hy,rfl⟩
      exact (hy ⟨y,rfl⟩).elim
    · intro U k a _ w hw
      refine ⟨U,le_rfl,hw,fun _ => a,?_⟩
      rw [Operations.rid]
      change (∑ _ : Fin 1, a * (R n).obj.map (homOfLE k).op 1) = a
      simp

lemma extend (ext : Expected.quotientExtension) {U : Opens X} (wu : W ≤ U)
    (s : Scalars A.ring U) (d : EmbeddingData A W F) :
    ∃ f : Cn n → ℂ, ∃ hf : HolomorphicOn f (disk n), Lifted s W F f hf := by
  have sub : d.T ⊤ ≤ U := fun _ h => wu (d.mem h)
  obtain ⟨a,ha⟩ := extendQuotient ext (B n) (stein n) d.quotientMap d.localSurj
    d.kernelFamily (A.ring.obj.map (homOfLE sub).op s)
  change d.app ⊤ a = A.ring.obj.map (homOfLE sub).op s at ha
  obtain ⟨g,hg,eg⟩ := existsFunction ⊤ a
  have hf : HolomorphicOn g (disk n) := (holomorphicIff diskOpen).2
    ((powerDifferentiable hg).mono fun z hz => ⟨pt z hz,trivial,rfl⟩)
  refine ⟨g,hf,fun x hx => ?_⟩
  obtain ⟨e,m,ed,dom,ec,r⟩ := d.charts x hx
  have ew : e.domain ≤ W := fun _ hy =>
    (show _ ∈ (W : Set X) ∩ tupleValue A F ⁻¹' (e.ambient : Set _) from dom ▸ hy).1
  refine ⟨e,m,ew,ed,ec,r,fun y k => ⟨ed (e.inside y),?_⟩⟩
  let w : W := ⟨y.val,ew y.property⟩
  have h : y.val ∈ d.T ⊤ := ⟨w,trivial,rfl⟩
  rw [← germ_res_apply A.ring.obj (homOfLE sub) y.val h s,← ha,d.app_germ]
  exact d.agrees w e r y.property ((d.val w).trans (ec y).symm) _ _ g (eg _ _) rfl

end EmbeddingData

theorem approximation_conditional (ext : Expected.quotientExtension)
    (matchTop : matchingType) : approximationType := by
  intro X A st K hk he U ku s
  obtain ⟨V,W,n,F,_,ow,kw,wv,cv,vu,_,_,emb⟩ :=
    Polyhedron.polyhedron A st K U hk he U.isOpen ku
  let D : Opens X := ⟨W,ow⟩
  have dw : closure W ⊆ closure V := wv.trans subset_closure
  have wu := dw.trans vu
  obtain ⟨d⟩ := EmbeddingData.ofEmbedding (W := D) emb
  obtain ⟨f,hf,lift⟩ := EmbeddingData.extend ext
    (show D ≤ U from fun _ h => wu (subset_closure h)) s d
  refine assemble matchTop st hk (W := D) s kw
    (cv.of_isClosed_subset isClosed_closure dw) wu F emb f hf
    (fun x hx => liftedValue lift x (kw hx)) ?_
  intro c t conv G _ gw gu
  exact liftedConvergence matchTop st lift c t conv G (fun _ h => gw (subset_closure h)) gu

theorem prescription_conditional (ext : Expected.quotientExtension)
    (matchTop : matchingType) : prescriptionType :=
  prescriptionOfApproximation (approximation_conditional ext matchTop)

theorem clopen_conditional (ext : Expected.quotientExtension)
    (matchTop : matchingType) : clopenType :=
  clopenOfPrescription (prescription_conditional ext matchTop)

end FourVolumes.AN05.Runge

theorem _root_.«FourVolumes».«AN05».«Runge».«approximation» : _root_.«FourVolumes».«AN05».«Runge».«approximationType» :=
  @_root_.«FourVolumes».«AN05».«Runge».«approximation_conditional» (@_root_.«FourVolumes».«AN05».«quotientExtension») (@_root_.«FourVolumes».«AN05».«SectionTopology».«matching»)
theorem _root_.«FourVolumes».«AN05».«Runge».«clopen» : _root_.«FourVolumes».«AN05».«Runge».«clopenType» :=
  @_root_.«FourVolumes».«AN05».«Runge».«clopen_conditional» (@_root_.«FourVolumes».«AN05».«quotientExtension») (@_root_.«FourVolumes».«AN05».«SectionTopology».«matching»)
theorem _root_.«FourVolumes».«AN05».«Runge».«prescription» : _root_.«FourVolumes».«AN05».«Runge».«prescriptionType» :=
  @_root_.«FourVolumes».«AN05».«Runge».«prescription_conditional» (@_root_.«FourVolumes».«AN05».«quotientExtension») (@_root_.«FourVolumes».«AN05».«SectionTopology».«matching»)
