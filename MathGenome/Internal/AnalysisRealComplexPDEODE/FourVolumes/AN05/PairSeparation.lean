import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PairSeparation
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RankPieces
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_OKA
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DimensionDrop
import Mathlib.Topology.MetricSpace.HausdorffDimension

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RankPieces
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SectionTopology
noncomputable section
open CategoryTheory TopologicalSpace Filter Topology Set Metric Module
namespace FourVolumes.AN05
namespace PairSep
set_option maxHeartbeats 200000
variable {X : TopCat.{0}} (A : ComplexSpace X) {n q m : ℕ}

open TopCat.Presheaf

def resVal (x : X) : analyticStalk A.ring x →+* ℂ :=
  let h := (A.cover x).choose_spec
  (SpaceCharts.chartAlgebra h.choose ⟨x,h.choose_spec⟩).2.choose

lemma val_global (x : X) (s : GlobalHolomorphic A) :
    globalValue A s x = resVal A x (globalGerm A s x) := by
  let h := (A.cover x).choose_spec
  let y : h.choose.domain := ⟨x,h.choose_spec⟩
  have H := (SpaceCharts.chartAlgebra h.choose y).2.choose_spec.2.1
  exact (H _).symm.trans (congrArg (resVal A x) (h.choose.onto y (globalGerm A s x)).choose_spec)

lemma val_scalar (x : X) (c : ℂ) : resVal A x (globalGerm A (A.scalar ⊤ c) x) = c := by
  let h := (A.cover x).choose_spec
  let y : h.choose.domain := ⟨x,h.choose_spec⟩
  unfold globalGerm
  rw [← germ_res_apply A.ring.obj (homOfLE (show h.choose.domain ≤ ⊤ from le_top)) _ y.property,
    A.natural]
  exact (SpaceCharts.chartAlgebra h.choose y).2.choose_spec.2.2.1 c

lemma val_proj (e : AnalyticChart A.toLocalComplexSheaf m) (x : e.domain)
    (g : germRing (e.coord x)) :
    resVal A x.val (e.proj x g) = germValue _ g := by
  let h := (A.cover x.val).choose_spec
  let y : h.choose.domain := ⟨x.val,h.choose_spec⟩
  have E : ∀ t, resVal A x.val t = 0 ↔ ¬ IsUnit t :=
    (SpaceCharts.chartAlgebra h.choose y).2.choose_spec.2.2.2.1
  obtain ⟨v,_,hv,hc,hu,_⟩ := (SpaceCharts.chartAlgebra e x).2
  let c := germValue _ g
  have eq : v (globalGerm A (A.scalar ⊤ c) x.val) = c := by
    unfold globalGerm
    rw [← germ_res_apply A.ring.obj (homOfLE (show e.domain ≤ ⊤ from le_top)) _ x.property,
      A.natural]
    exact hc c
  have H := (E (e.proj x g - globalGerm A (A.scalar ⊤ c) x.val)).mpr
    ((hu _).mp (by rw [map_sub,hv,eq]; exact sub_self _))
  rw [map_sub,val_scalar] at H
  exact sub_eq_zero.mp H

abbrev O (A : ComplexSpace X) := SheafOfModules.unit A.ring
local instance globalTopology : TopologicalSpace (GlobalHolomorphic A) :=
  SectionTopology.canonical A (O A) ⊤

def eval (U : Opens X) (x : U) : Scalars A.ring U →+* ℂ :=
  (resVal A x.val).comp (germ A.ring.obj U x.val x.property).hom

lemma localRep (e : AnalyticChart A.toLocalComplexSheaf m) {U : Opens X}
    (s : Scalars A.ring U) (x : e.domain) (hx : x.val ∈ U) :
    ∃ (f : Cn m → ℂ), ∀ᶠ z in 𝓝 (e.coord x), DifferentiableAt ℂ f z ∧
      ∀ y : e.domain, e.coord y = z → ∀ h : y.val ∈ U, eval A U ⟨y.val,h⟩ s = f z := by
  obtain ⟨V,f,hf,W,h,i,hw,H⟩ := SpaceCharts.sectionExtension e x U hx s
  obtain ⟨T,oT,eq⟩ := e.embedding.isInducing.isOpen_iff.mp
    (W.isOpen.preimage (continuous_subtype_val (p := fun t : X => t ∈ e.domain)))
  have tx : e.coord x ∈ T := show x ∈ e.coord ⁻¹' T by rw [eq]; exact hw
  refine ⟨f,?_⟩
  filter_upwards [oT.mem_nhds tx,V.isOpen.mem_nhds (show e.coord x ∈ V from
    (H ⟨x.val,hw⟩).choose)] with z hz hv
  refine ⟨(powerDifferentiable hf).differentiableAt (V.isOpen.mem_nhds hv),?_⟩
  rintro y rfl hy
  have wy : y.val ∈ W := show y ∈ Subtype.val ⁻¹' (W : Set X) by rw [← eq]; exact hz
  obtain ⟨_,he⟩ := H ⟨y.val,wy⟩
  exact (congrArg (resVal A y.val) he).trans (val_proj A e y _)

lemma evalCont (U : Opens X) (s : Scalars A.ring U) :
    Continuous fun x : U => eval A U x s := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨d,e,hx⟩ := A.cover x.val
  let W := U ⊓ e.domain
  let a : W := ⟨x.val,x.property,hx⟩
  let i : W → U := fun y => ⟨y.val,y.property.1⟩
  let j : W → e.domain := fun y => ⟨y.val,y.property.2⟩
  have oi : IsOpenEmbedding i := IsOpenEmbedding.of_comp
    i U.isOpen.isOpenEmbedding_subtypeVal
    W.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨f,hf⟩ := localRep A e s (j a) x.property
  have cj : Continuous (e.coord ∘ j) := e.embedding.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  apply (oi.continuousAt_iff (x := a)).mp
  have cf : ContinuousAt f ((e.coord ∘ j) a) := hf.self_of_nhds.1.continuousAt
  apply (cf.comp (f := e.coord ∘ j) (cj.continuousAt (x := a))).congr
  filter_upwards [cj.continuousAt (x := a) |>.eventually hf] with y hy
  exact (hy.2 (j y) rfl y.property.1).symm

open SectionTopology
def toMap (U : Opens X) (s : Scalars A.ring U) : C(↥U,ℂ) :=
  ⟨_,evalCont A U s⟩

def addEval (U : Opens X) (x : U) : Sections (O A) U →+ ℂ :=
  (eval A U x).toAddMonoidHom

lemma eval_smul (U : Opens X) (x : U) (r : Scalars A.ring U) (s : Sections (O A) U) :
    addEval A U x (r • s) = eval A U x r * eval A U x s :=
  map_mul (eval A U x) r s

lemma eval_q (P : Patch A (O A)) (b : Coeff P.D) (y : P.W) :
    eval A P.W y (P.q b) = b.val ⟨P.e.coord ⟨y.val,P.sub y.property⟩,(P.cut _).mp y.property⟩ := by
  obtain ⟨g,hg,eg⟩ := b.property
  let z : P.D := ⟨P.e.coord ⟨y.val,P.sub y.property⟩,(P.cut _).mp y.property⟩
  apply Eq.trans _ (eg z)
  have h := P.germs b g hg eg y
  exact (congrArg (resVal A y.val) h).trans (val_proj A P.e ⟨y.val,P.sub y.property⟩ _)

lemma lift_eval (P : Patch A (O A)) (a : Fin P.rank → Coeff P.D) (y : P.W) :
    addEval A P.W y (P.lift a) =
      ∑ i, (a i).val ⟨P.e.coord ⟨y.val,P.sub y.property⟩,(P.cut _).mp y.property⟩ *
        eval A P.W y (P.row i) := by
  unfold Patch.lift
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_smul,eval_q]

/-- The local lifts give a jointly continuous evaluation formula, hence a continuous map into the compact-open function space. -/
lemma patchCont (P : Patch A (O A)) :
    @Continuous _ _ P.space _ (toMap A P.W) := by
  apply continuous_coinduced_dom.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  let e : P.W → P.D := fun y => ⟨P.e.coord ⟨y.val,P.sub y.property⟩,
    (P.cut _).mp y.property⟩
  have ce : Continuous e :=
    (P.e.embedding.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  let _ := P.D.isOpen.locallyCompactSpace
  let f := fun z : (Fin P.rank → Coeff P.D) × P.W =>
    ∑ i, (z.1 i).val (e z.2) * eval A P.W z.2 (P.row i)
  have cf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp continuous_fst).subtype_val.eval
      (ce.comp continuous_snd)).mul ((evalCont A _ _).comp continuous_snd)
  apply cf.congr
  rintro ⟨a,y⟩
  exact (lift_eval A P a y).symm

lemma joint (ch : chartType) (coh : coherent (O A)) (lc : WeaklyLocallyCompactSpace X) :
    Continuous fun z : GlobalHolomorphic A × X => globalValue A z.1 z.2 := by
  have := A.hausdorff
  refine continuous_iff_continuousAt.mpr fun ⟨s,x⟩ => ?_
  obtain ⟨P,hx⟩ := (ch A (O A) coh).1 ⊤ ⟨x,trivial⟩
  let _ := P.val.W.isOpen.locallyCompactSpace
  let _ : TopologicalSpace (Sections (O A) P.val.W) := P.val.space
  have cr : @Continuous _ _ (globalTopology A) P.val.space (restrict (O A) P.property) :=
    continuous_iInf_dom (t₁ := test A (O A) ⊤) (i := P) continuous_induced_dom
  have C : Continuous fun z : GlobalHolomorphic A × P.val.W =>
      toMap A P.val.W (restrict (O A) P.property z.1) z.2 :=
    (((patchCont A P.val).comp cr).comp continuous_fst).eval continuous_snd
  apply ((IsOpenEmbedding.id.prodMap P.val.W.isOpen.isOpenEmbedding_subtypeVal).continuousAt_iff
    (x := (s,⟨x,hx⟩))).mp
  apply Continuous.continuousAt
  apply C.congr
  rintro ⟨a,y⟩
  exact (congrArg (resVal A y.val) (germ_res_apply A.ring.obj (homOfLE P.property)
    y.val y.property a)).trans (val_global A y.val a).symm

/-- Countable gluing with arbitrary restriction. -/
def Covered {Y : Type} (P : Set Y → Prop) (S : Set Y) : Prop :=
  ∀ Q : Set Y → Prop, (∀ T, P T → Q T) →
    (∀ {ι : Type} [Countable ι] (t : ι → Set Y) (U : Set Y), U ⊆ ⋃ i, t i →
      (∀ i, Q (t i)) → Q U) → Q S

lemma glue {Y ι : Type} {P : Set Y → Prop} {S : Set Y} [Countable ι]
    (t : ι → Set Y) (hs : S ⊆ ⋃ i, t i) (h : ∀ i, Covered P (t i)) : Covered P S :=
  fun Q a b => b t S hs (fun i => h i Q a b)

lemma localCover {Y Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z]
    {P : Set Y → Prop} {S : Set Y} {V : Set Z} (g : Z → Y) (hs : S ⊆ g '' V)
    (h : ∀ z ∈ V, ∃ W, IsOpen W ∧ z ∈ W ∧ Covered P (g '' W)) : Covered P S := by
  choose W o m c using fun z : V => h z z.property
  obtain ⟨I,hI,e⟩ := isOpen_iUnion_countable W o
  let _ := hI.to_subtype
  refine glue (fun i : I => g '' W i.val) ?_ (fun i => c i.val)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hs hy
  have hz' : z ∈ ⋃ i ∈ I, W i := e.symm ▸ (mem_iUnion.mpr ⟨⟨z,hz⟩,m _⟩ : z ∈ ⋃ i, W i)
  obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hz'
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,mem_image_of_mem g hw⟩

variable {Y : Type} {ι : Type}
def Graph (F : Y → Cn n) (G : ι → Y → ℂ) (S : Set Y) : Prop :=
  ∃ (D : Set (Cn n)) (u : ι → Cn n → ℂ), (∀ i, DifferentiableOn ℂ (u i) D) ∧
    ∀ x ∈ S, F x ∈ D ∧ ∀ i, u i (F x) = G i x

/-- Discreteness forces the second ball in constant rank coordinates to be a point. The inverse on the first factor then describes all tests as functions of the common value. -/
lemma piece (rankThm : Expected.holomorphicConstantRank)
    {F : Y → Cn n} {G : ι → Y → ℂ} {d : ℕ} (g : Cn d → Y)
    {V : Set (Cn d)} {f : Cn d → Cn n} (hf : HolomorphicMapOn f V)
    (ef : ∀ z ∈ V, F (g z) = f z)
    (hG : ∀ i, DifferentiableOn ℂ (G i ∘ g) V)
    (hd : ∀ x ∈ V, ∀ᶠ y in 𝓝 x, f y = f x → y = x)
    (r : ℕ) (hr : ∀ z ∈ V, finrank ℂ (fderiv ℂ f z).range = r) :
    Covered (Graph F G) (g '' V) := by
  apply localCover g (Subset.refl _)
  intro a ha
  obtain ⟨p,q,W,ε,k,h,he,ow,aw,wv,_,dk,mf,mk,lk,lf,_,_,eh⟩ :=
    rankThm hf ha (hr a ha) (fun z hz => (hr z hz).le)
  let b := p (f a)
  let c := q a
  have hb : b ∈ ball b ε := mem_ball_self he
  have hc : c ∈ ball c ε := mem_ball_self he
  let B := ball b ε ×ˢ ball c ε
  have ob : IsOpen B := isOpen_ball.prod isOpen_ball
  have zero : d-r = 0 := by
    by_contra hne
    have : Nonempty (Fin (d-r)) := ⟨⟨0,Nat.pos_of_ne_zero hne⟩⟩
    have hcK : ContinuousAt k (b,c) :=
      dk.continuousOn.continuousAt (ob.mem_nhds (x := (b,c)) ⟨hb,hc⟩)
    have cp : Continuous (fun z : Cn (d-r) => (b,z)) := continuous_const.prodMk continuous_id
    have L : ContinuousAt (fun z => k (b,z)) c :=
      hcK.comp_of_eq (cp.continuousAt (x := c)) rfl
    have H := hd (k (b,c)) (wv (mk (x := (b,c)) ⟨hb,hc⟩))
    have ev : ∀ᶠ z in 𝓝 c, z = c := by
      filter_upwards [L.eventually H, ball_mem_nhds c he] with z hz hzc
      have eq := hz ((eh b hb z hzc).trans (eh b hb c hc).symm)
      have e1 : q (k (b,z)) = z := congrArg Prod.snd (lf (x := (b,z)) ⟨hb,hzc⟩)
      have e2 : q (k (b,c)) = c := congrArg Prod.snd (lf (x := (b,c)) ⟨hb,hc⟩)
      exact e1.symm.trans ((congrArg q eq).trans e2)
    exact infinite_of_mem_nhds c ev (Set.finite_singleton c)
  have : IsEmpty (Fin (d-r)) := Fin.isEmpty_iff.mpr zero
  let D := p ⁻¹' ball b ε
  let t := fun z => (p z,c)
  have mt : MapsTo t D B := fun _ hz => ⟨hz,hc⟩
  have dt : DifferentiableOn ℂ t D := p.differentiable.differentiableOn.prodMk
    (differentiableOn_const _)
  refine ⟨W,ow,aw,fun Q aQ _ => aQ _ ⟨D,fun i => (G i ∘ g) ∘ k ∘ t,
    fun i => (hG i).comp (dk.comp dt mt) (fun _ hz => wv (mk (mt hz))),?_⟩⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [ef z (wv hz)]
  refine ⟨(mf hz).1,fun i => ?_⟩
  have eq : t (f z) = (p (f z),q z) := Prod.ext rfl (Subsingleton.elim _ _)
  exact congrArg (G i ∘ g) ((congrArg k eq).trans (lk hz))

def bad (F : Y → Cn n) (G : Option (Fin q) → Y → ℂ) (S T : Set Y) : Set (Cn q) :=
  {a | ∃ x ∈ S, ∃ y ∈ T, F x = F y ∧ G none x ≠ G none y ∧
    ∀ j, G (some j) x + a j * G none x = G (some j) y + a j * G none y}

/-- On two graph patches the bad parameters are a differentiable image of a subset of the common target. -/
lemma thin {F : Y → Cn n} {G : Option (Fin q) → Y → ℂ} {S T : Set Y}
    (hs : Graph F G S) (ht : Graph F G T) :
    dimH (bad F G S T) ≤ finrank ℝ (Cn n) := by
  obtain ⟨D,u,du,hu⟩ := hs
  obtain ⟨E,v,dv,hv⟩ := ht
  let R := {z | z ∈ D ∧ z ∈ E ∧ u none z ≠ v none z}
  let f : Cn n → Cn q := fun z j =>
    (v (some j) z - u (some j) z) * (u none z - v none z)⁻¹
  have U (i) : DifferentiableOn ℂ (u i) R := (du i).mono fun _ h => h.1
  have V (i) : DifferentiableOn ℂ (v i) R := (dv i).mono fun _ h => h.2.1
  have df : DifferentiableOn ℂ f R := differentiableOn_pi.mpr fun j =>
    ((V (some j)).sub (U (some j))).mul (((U none).sub (V none)).inv
      (fun _ h => sub_ne_zero.mpr h.2.2))
  refine le_trans (dimH_mono (t := f '' R) ?_) (df.dimH_image_le.trans
    ((dimH_mono (subset_univ R)).trans_eq (Real.dimH_univ_eq_finrank _)))
  rintro a ⟨x,hx,y,hy,e,ne,h⟩
  obtain ⟨d,ux⟩ := hu x hx
  obtain ⟨b,vy⟩ := hv y hy
  rw [← e] at b vy
  refine ⟨F x,⟨d,b,by rwa [ux,vy]⟩,?_⟩
  funext j
  dsimp [f]
  rw [ux,vy,ux,vy,← div_eq_mul_inv,div_eq_iff (sub_ne_zero.mpr ne)]
  linear_combination -(h j)

lemma denseBad {F : Y → Cn n} {G : Option (Fin q) → Y → ℂ}
    (h : Covered (Graph F G) univ) (hn : n + 1 ≤ q) :
    Dense (bad F G univ univ)ᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  have lt : finrank ℝ (Cn n) < finrank ℝ (Cn q) := by
    simp [Cn,finrank_pi_fintype,Complex.finrank_real_complex]
    omega
  refine lt_of_le_of_lt ?_ (Nat.cast_lt.mpr lt)
  apply h (fun S => dimH (bad F G S univ) ≤ finrank ℝ (Cn n))
  · intro S hs
    apply h (fun T => dimH (bad F G S T) ≤ finrank ℝ (Cn n)) (fun _ => thin hs)
    intro κ _ t U sub H
    refine (dimH_mono (t := ⋃ i, bad F G S (t i)) ?_).trans ?_
    · rintro a ⟨x,hx,y,hy,e⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hy)
      exact mem_iUnion.mpr ⟨i,x,hx,y,hi,e⟩
    rw [dimH_iUnion]
    exact iSup_le H
  intro κ _ t U sub H
  refine (dimH_mono (t := ⋃ i, bad F G (t i) univ) ?_).trans ?_
  · rintro a ⟨x,hx,y,hy,e⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub hx)
    exact mem_iUnion.mpr ⟨i,x,hi,y,hy,e⟩
  rw [dimH_iUnion]
  exact iSup_le H

def tests (f : Cn m → Cn n) : RankTests m where
  t := 1
  m := fun _ => n
  f := fun _ => f
  s := 0
  rows := Fin.elim0
  cols := Fin.elim0
  mat := fun i => Fin.elim0 i

abbrev vals {ι : Type} (G : ι → GlobalHolomorphic A) (i : ι) (x : X) :=
  globalValue A (G i) x

def tuple (F : Fin n → GlobalHolomorphic A) (x : X) : Cn n := fun i => vals A F i x

lemma reps [Finite ι] (G : ι → GlobalHolomorphic A)
    (e : AnalyticChart A.toLocalComplexSheaf m) (x : e.domain) :
    ∃ (u : ι → Cn m → ℂ), ∀ᶠ z in 𝓝 (e.coord x), ∀ i, DifferentiableAt ℂ (u i) z ∧
      ∀ y : e.domain, e.coord y = z → vals A G i y.val = u i z := by
  choose u hu using fun i => localRep A e (U := ⊤) (G i) x trivial
  refine ⟨u,eventually_all.mpr fun i => ?_⟩
  filter_upwards [hu i] with z hz
  exact ⟨hz.1,fun y hy => (val_global A y.val _).trans (hz.2 y hy trivial)⟩

/-- Restrict a chart to simultaneous representatives and apply the rank decomposition to the representative of F. -/
lemma graphCover [SecondCountableTopology X] [Finite ι]
    (rankThm : Expected.holomorphicConstantRank) (rp : Expected.rankPieces)
    (F : Fin n → GlobalHolomorphic A) (G : ι → GlobalHolomorphic A)
    (disc : ∀ z, _root_.IsDiscrete {x | tuple A F x = z}) :
    Covered (Graph (tuple A F) (vals A G)) univ := by
  classical
  refine localCover (V := univ) (id : X → X) (by simp) ?_
  intro x _
  obtain ⟨m,e,hx⟩ := A.cover x
  let a : e.domain := ⟨x,hx⟩
  have : Nonempty e.domain := ⟨a⟩
  let j := Function.invFun e.coord
  let t := fun z => (j z).val
  have jt : Function.LeftInverse j e.coord := Function.leftInverse_invFun e.embedding.injective
  have tj : ∀ z ∈ range e.coord, e.coord (j z) = z := by
    rintro _ ⟨y,rfl⟩
    rw [jt y]
  obtain ⟨v,hv⟩ := reps A F e a
  obtain ⟨u,hu⟩ := reps A G e a
  obtain ⟨U,hU,oU,aU⟩ := _root_.mem_nhds_iff.mp ((e.ambient.isOpen.eventually_mem (e.inside a)).and
    (hv.and hu))
  let f : Cn m → Cn n := fun z i => v i z
  have hf : HolomorphicMapOn f U := (holomorphicMapIff oU).mpr
    (differentiableOn_pi.mpr fun i z hz => ((hU hz).2.1 i).1.differentiableWithinAt)
  let Z := U ∩ range e.coord
  have an : IsAnalyticSubset U Z := by
    refine ⟨oU,inter_subset_left,fun z hz => ⟨U,oU,hz,Subset.rfl,e.count,e.eqn,
      fun i => (holomorphicIff oU).mpr ((powerDifferentiable (e.holo i)).mono
        (fun _ h => (hU h).1)),fun w hw => ?_⟩⟩
    simp only [Z,mem_inter_iff,e.image,mem_ofPred_eq,hw,true_and]
    exact and_iff_right (hU hw).1
  obtain ⟨C,hC,eqC,R⟩ := rp (tests f) an ⟨fun _ => hf,fun i => Fin.elim0 i⟩
  refine ⟨Subtype.val '' (e.coord ⁻¹' U),e.domain.isOpen.isOpenMap_subtype_val _
    (oU.preimage e.embedding.continuous),⟨a,aU,rfl⟩,?_⟩
  let _ := hC.to_subtype
  rw [image_id]
  refine glue (fun P : C => t '' P.val) ?_ ?_
  · rintro _ ⟨y,hy,rfl⟩
    have h : e.coord y ∈ ⋃₀ C := eqC.symm ▸ (show e.coord y ∈ Z from ⟨hy,mem_range_self _⟩)
    obtain ⟨P,hP,w⟩ := mem_sUnion.mp h
    exact mem_iUnion.mpr ⟨⟨P,hP⟩,e.coord y,w,congrArg Subtype.val (jt y)⟩
  intro P
  have sub : P.val ⊆ Z := (subset_sUnion_of_mem P.property).trans_eq eqC
  obtain ⟨_,d,V,g,W,p,hg,im,_,_,left,rank,_⟩ := R P.val P.property
  obtain ⟨r,hr⟩ := rank ⟨0,by exact Nat.zero_lt_one⟩
  have mg : MapsTo g V Z := fun _ h => sub (im ▸ mem_image_of_mem g h)
  have dg := (holomorphicMapIff hg.1).mp hg
  have ef : ∀ z ∈ V, tuple A F (t (g z)) = f (g z) :=
    fun z hz => funext fun i => ((hU (mg hz).1).2.1 i).2 _ (tj _ (mg hz).2)
  rw [← im,image_image]
  refine piece rankThm (t ∘ g) (f := f ∘ g) ((holomorphicMapIff hg.1).mpr
    (((holomorphicMapIff oU).mp hf).comp dg (fun _ h => (mg h).1))) ef ?_ ?_ r hr
  · intro i
    have du : DifferentiableOn ℂ (u i) U :=
      fun _ h => ((hU h).2.2 i).1.differentiableWithinAt
    exact (du.comp dg (fun _ h => (mg h).1)).congr fun z hz =>
      ((hU (mg hz).1).2.2 i).2 _ (tj _ (mg hz).2)
  intro z hz
  have cj : ContinuousOn (j ∘ g) V := continuousOn_iff_continuous_domRestrict.mpr
    (e.embedding.isInducing.continuous_iff.mpr
      (dg.continuousOn.domRestrict.congr fun y => (tj _ (mg y.property).2).symm))
  have ct : ContinuousOn (t ∘ g) V := continuous_subtype_val.comp_continuousOn cj
  obtain ⟨L,oL,hL⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (disc (f (g z))) _
    (show t (g z) ∈ {x | tuple A F x = f (g z)} from ef z hz)
  have lz : t (g z) ∈ L := ((show t (g z) ∈ L ∩ {x | tuple A F x = f (g z)}
    by rw [hL]; exact mem_singleton _)).1
  filter_upwards [hg.1.mem_nhds hz,(ct.continuousAt (hg.1.mem_nhds hz)).eventually
    (oL.eventually_mem lz)] with y hy ly
  intro eq
  have eqt : t (g y) = t (g z) := hL.subset ⟨ly,(ef y hy).trans eq⟩
  exact left.injOn hy hz ((tj _ (mg hy).2).symm.trans
    ((congrArg e.coord (Subtype.ext eqt)).trans (tj _ (mg hz).2)))

lemma perturbCont [SecondCountableTopology X] (mat : matchingType) (coh : coherent (O A))
    (H : Fin q → GlobalHolomorphic A) (u : GlobalHolomorphic A) :
    Continuous (fun a : Cn q => fun i => H i + A.scalar ⊤ (a i) * u) := by
  let _ : TopologicalSpace (Sections (O A) ⊤) := canonical A (O A) ⊤
  let _ := Module.compHom (Sections (O A) ⊤) (A.scalar ⊤)
  obtain ⟨ha,hs,_⟩ := (mat A (O A) coh ⊤).1
  have C : Continuous fun a : Cn q => fun i =>
      (show Sections (O A) ⊤ from H i) + a i • (show Sections (O A) ⊤ from u) :=
    continuous_pi fun i => continuous_const.add ((continuous_apply i).smul continuous_const)
  exact C

lemma perturbedVal (s u : GlobalHolomorphic A) (a : ℂ) (x : X) :
    globalValue A (s + A.scalar ⊤ a * u) x =
    globalValue A s x + a * globalValue A u x := by
  simp only [val_global]
  change eval A ⊤ ⟨x,trivial⟩ (s + A.scalar ⊤ a * u) = _
  rw [map_add,map_mul,show eval A ⊤ ⟨x,trivial⟩ (A.scalar ⊤ a) = a from val_scalar A x a]
  rfl

def avoids (q : ℕ) (K : Set (X × X)) : Set (Fin q → GlobalHolomorphic A) :=
  {H | ∀ p ∈ K, ∃ j, globalValue A (H j) p.1 ≠ globalValue A (H j) p.2}

lemma openAvoid {E Z : Type} [TopologicalSpace E] [TopologicalSpace Z]
    {v : E → Z → ℂ} (ev : Continuous fun z : E × Z => v z.1 z.2)
    (K : Set (Z × Z)) (hk : IsCompact K) :
    IsOpen {H : Fin q → E | ∀ p ∈ K, ∃ j, v (H j) p.1 ≠ v (H j) p.2} := by
  have := isCompact_iff_compactSpace.mp hk
  let B : Set ((Fin q → E) × K) := {z | ∀ i, v (z.1 i) z.2.val.1 = v (z.1 i) z.2.val.2}
  have closed : IsClosed B := by
    simp only [B,ofPred_forall]
    apply isClosed_iInter
    intro i
    have h : Continuous fun z : (Fin q → E) × K => z.1 i := (continuous_apply i).comp continuous_fst
    have k : Continuous fun z : (Fin q → E) × K => z.2.val := continuous_snd.subtype_val
    exact isClosed_eq (ev.comp (h.prodMk k.fst)) (ev.comp (h.prodMk k.snd))
  convert (isClosedMap_fst_of_compactSpace B closed).isOpen_compl using 1
  ext H
  simp [B,Set.mem_image,Prod.exists,Subtype.exists]

lemma denseAvoid [SecondCountableTopology X] (mat : matchingType) (coh : coherent (O A))
    (rankThm : Expected.holomorphicConstantRank) (rp : Expected.rankPieces)
    (F : Fin n → GlobalHolomorphic A) (disc : ∀ z, _root_.IsDiscrete {x | tuple A F x = z})
    (hn : n + 1 ≤ q) (u : GlobalHolomorphic A) (K : Set (X × X))
    (sub : ∀ p ∈ K, tuple A F p.1 = tuple A F p.2 ∧ globalValue A u p.1 ≠ globalValue A u p.2) :
    Dense (avoids A q K) := by
  intro H
  let G : Option (Fin q) → GlobalHolomorphic A := fun i => i.elim u H
  have D := denseBad (graphCover A rankThm rp F G disc) hn
  let f := fun a : Cn q => fun i => H i + A.scalar ⊤ (a i) * u
  have cf : Continuous f := perturbCont A mat coh H u
  have eq : f 0 = H := by ext i; simp [f]
  rw [← eq]
  refine closure_mono ?_ (mem_closure_image cf.continuousAt (D 0))
  rintro _ ⟨a,ha,rfl⟩ p hp
  by_contra! he
  apply ha
  refine ⟨p.1,trivial,p.2,trivial,(sub p hp).1,(sub p hp).2,fun j => ?_⟩
  simpa only [f,perturbedVal,vals,G,Option.elim] using he j

end PairSep

open PairSep SectionTopology in
theorem pairSeparation_conditional (rp : Expected.rankPieces) (ch : chartType)
    (mat : matchingType) : Expected.pairSeparation := by
  intro X A stein n q F disc hn
  let _ := globalTopology A
  let _ := stein.1
  let _ := A.hausdorff
  let _ := SpaceCharts.compactCharts A
  have coh := Oka.okaSpace A
  have ev := joint A ch coh ‹_›
  have c (s : GlobalHolomorphic A) : Continuous (globalValue A s) :=
    ev.comp (continuous_const.prodMk continuous_id)
  have ct : Continuous (tuple A F) := continuous_pi fun i => c (F i)
  let E : Set (X × X) := {p | tuple A F p.1 = tuple A F p.2}
  have closed : IsClosed E := isClosed_eq (ct.comp continuous_fst) (ct.comp continuous_snd)
  let S := {p : X × X | p.1 ≠ p.2 ∧ p ∈ E}
  have h (p : S) : ∃ W : Set (X × X), IsOpen W ∧ p.val ∈ W ∧
      ∃ V ∈ residual (Fin q → GlobalHolomorphic A), V ⊆ avoids A q (W ∩ E) := by
    obtain ⟨u,hu⟩ := stein.2.2.2.1 _ _ p.property.1
    have op : IsOpen {z : X × X | globalValue A u z.1 ≠ globalValue A u z.2} :=
      isOpen_ne_fun ((c u).comp continuous_fst) ((c u).comp continuous_snd)
    obtain ⟨K,hK,m,sub⟩ := exists_compact_subset op (x := p.val) hu
    refine ⟨interior K,isOpen_interior,m,avoids A q (K ∩ E),
      residual_of_dense_open (openAvoid (v := globalValue A) ev _ (hK.inter_right closed))
        (denseAvoid A mat coh holomorphicConstantRank rp F disc hn u _ fun z hz =>
          ⟨hz.2,sub hz.1⟩),?_⟩
    exact fun _ hv z hz => hv z ⟨interior_subset hz.1,hz.2⟩
  choose W o m V hv sub using h
  obtain ⟨I,hI,eq⟩ := isOpen_iUnion_countable W o
  let _ := hI.to_subtype
  refine mem_of_superset (countable_iInter_mem.mpr (fun i : I => hv i.val)) ?_
  intro H hH x y ne fe
  have e : (x,y) ∈ E := funext fe
  let p : S := ⟨(x,y),ne,e⟩
  have w : (x,y) ∈ ⋃ i ∈ I, W i := by rw [eq]; exact mem_iUnion.mpr ⟨p,m p⟩
  obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp w
  exact sub i (mem_iInter.mp hH ⟨i,hi⟩) (x,y) ⟨hw,e⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«pairSeparation» : _root_.«FourVolumes».«AN05».«Expected».«pairSeparation» :=
  @_root_.«FourVolumes».«AN05».«pairSeparation_conditional» (@_root_.«FourVolumes».«AN05».«rankPieces») (@_root_.«FourVolumes».«AN05».«SectionTopology».«chart») (@_root_.«FourVolumes».«AN05».«SectionTopology».«matching»)
