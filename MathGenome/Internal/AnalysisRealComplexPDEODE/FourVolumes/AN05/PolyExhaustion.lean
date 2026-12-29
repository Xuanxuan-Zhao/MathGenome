import Mathlib.Data.Fin.Tuple.Embedding
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PolyExhaustion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_DIVISION
import Mathlib.Topology.Compactness.SigmaCompact

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C06_POLYHEDRON
noncomputable section
open TopologicalSpace Filter Topology CategoryTheory TopCat.Presheaf
universe u
namespace FourVolumes.AN05.PolyExhaustion
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{u}} {A : ComplexSpace X} {n m : ℕ}

lemma scalarGerm (A : ComplexSpace X) (U : Opens X) (x : X) (h : x ∈ U) (c : ℂ) :
    germ A.ring.obj U x h (A.scalar U c) = globalGerm A (A.scalar ⊤ c) x := by
  rw [← A.natural (homOfLE (show U ≤ ⊤ from le_top)) c, germ_res_apply]
  rfl

lemma residue (e : AnalyticChart A.toLocalComplexSheaf n) (y : e.domain) :
    ∃ v : analyticStalk A.ring y.val →+* ℂ,
      (∀ g, v (e.proj y g) = germValue _ g) ∧
      (∀ c, v (globalGerm A (A.scalar ⊤ c) y.val) = c) ∧
      ∀ s, v (globalGerm A s y.val) = globalValue A s y.val := by
  obtain ⟨v,_,hv,hc,hu,_⟩ := (SpaceCharts.chartAlgebra e y).2
  have vc (c) : v (globalGerm A (A.scalar ⊤ c) y.val) = c := by
    rw [← scalarGerm A e.domain _ y.property]; exact hc c
  refine ⟨v,hv,vc,fun s => ?_⟩
  let d := (A.cover y.val).choose_spec.choose
  let z : d.domain := ⟨y.val,(A.cover y.val).choose_spec.choose_spec⟩
  obtain ⟨w,_,hw,hd,hk,_⟩ := (SpaceCharts.chartAlgebra d z).2
  let t := globalGerm A s y.val
  have E : globalValue A s y.val = w t := by
    exact (hw _).symm.trans (congrArg w (d.onto z t).choose_spec)
  rw [E]
  have H : w (t - globalGerm A (A.scalar ⊤ (w t)) y.val) = 0 := by
    rw [map_sub, ← scalarGerm A d.domain _ z.property, hd, sub_self]
  have L := (hu _).mpr ((hk _).mp H)
  rw [map_sub,vc] at L
  exact sub_eq_zero.mp L

lemma liftSection (e : AnalyticChart A.toLocalComplexSheaf n) (x : e.domain)
    (s : GlobalHolomorphic A) :
    ∃ (V : Opens (Cn n)) (f : Cn n → ℂ) (hf : HolomorphicOn f V)
      (W : Opens X) (h : W ≤ e.domain), x.val ∈ W ∧
      ∀ y : W, ∃ hy : e.coord ⟨y.val,h y.property⟩ ∈ V,
        globalGerm A s y.val = e.proj ⟨y.val,h y.property⟩ (ambientGerm f V.isOpen hf _ hy) ∧
        globalValue A s y.val = f (e.coord ⟨y.val,h y.property⟩) := by
  obtain ⟨V,f,hf,W,h,_,hx,H⟩ := SpaceCharts.sectionExtension e x ⊤ trivial s
  refine ⟨V,f,hf,W,h,hx,fun y => ?_⟩
  obtain ⟨hy,he⟩ := H y
  obtain ⟨v,hv,_,hs⟩ := residue e ⟨y.val,h y.property⟩
  exact ⟨hy,he,(hs s).symm.trans ((congrArg v he).trans (hv _))⟩

lemma cont (s : GlobalHolomorphic A) : Continuous (globalValue A s) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨_,e,hx⟩ := A.cover x
  obtain ⟨V,f,hf,W,h,hw,H⟩ := liftSection e ⟨x,hx⟩ s
  have C : Continuous (fun y : W => f (e.coord ⟨y.val,h y.property⟩)) :=
    (powerDifferentiable hf).continuousOn.comp_continuous
      (e.embedding.continuous.comp (continuous_subtype_val.subtype_mk _)) (fun y => (H y).choose)
  exact (show ContinuousOn (globalValue A s) W from continuousOn_iff_continuous_domRestrict.mpr
    (C.congr fun y => (H y).choose_spec.2.symm)).continuousAt (W.isOpen.mem_nhds hw)

def base (z : Cn (n+1)) : Cn n := fun i => z i.castSucc
def graph (f : Cn n → ℂ) (z : Cn n) : Cn (n+1) := Fin.snoc z (f z)
@[simp] lemma bg (f : Cn n → ℂ) (z) : base (graph f z) = z := by ext; simp [base,graph]
@[simp] lemma gl (f : Cn n → ℂ) (z) : graph f z (Fin.last n) = f z := by simp [graph]
lemma db : Differentiable ℂ (@base n) := by unfold base; fun_prop
lemma dg {V : Opens (Cn n)} {f : Cn n → ℂ} (hf : HolomorphicOn f V) :
    DifferentiableOn ℂ (graph f) V := by
  apply differentiableOn_pi.mpr
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [gl] using powerDifferentiable hf
  | cast j => simp [graph]; fun_prop

def pull {a : Cn n} {b : Cn m} (p : Cn m → Cn n) (hp : DifferentiableAt ℂ p b)
    (h : p b = a) (H : ∀ᶠ z in 𝓝 b, DifferentiableAt ℂ p z) :
    germRing a →+* germRing b where
  toFun g := ⟨g.val.compTendsto p (h ▸ hp.continuousAt.tendsto), by
    obtain ⟨f,⟨U,o,k,F⟩,hg⟩ := g.property
    rw [← hg]
    obtain ⟨D,d,r,t⟩ := _root_.mem_nhds_iff.mp (inter_mem H
      (hp.continuousAt.preimage_mem_nhds (o.mem_nhds (h.symm ▸ k))))
    exact ⟨f ∘ p,⟨D,r,t,(holomorphicIff r).2 ((powerDifferentiable F).comp
      (fun z hz => (d hz).1.differentiableWithinAt) fun z hz => (d hz).2)⟩,rfl⟩⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' := by rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩; exact Subtype.ext rfl
  map_mul' := by rintro ⟨_,f,_,rfl⟩ ⟨_,g,_,rfl⟩; exact Subtype.ext rfl

def up {a : Cn n} {b : Cn (n+1)} (h : base b = a) :=
  pull base (db b) h (Eventually.of_forall db)

variable {V : Opens (Cn n)} {f : Cn n → ℂ}
def down (hf : HolomorphicOn f V) {a : Cn n} {b : Cn (n+1)} (ha : a ∈ V)
    (h : graph f a = b) :=
  pull (graph f) ((dg hf).differentiableAt (V.isOpen.mem_nhds ha)) h
    ((V.isOpen.eventually_mem ha).mono fun _ hz =>
      (dg hf).differentiableAt (V.isOpen.mem_nhds hz))

lemma du (hf : HolomorphicOn f V) {a : Cn n} {b : Cn (n+1)} (ha : a ∈ V)
    (h : graph f a = b) (k : base b = a) (g : germRing a) :
    down hf ha h (up k g) = g := by
  rcases g with ⟨_,p,_,rfl⟩
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show (fun z => p (base (graph f z))) =ᶠ[𝓝 a] p from
    Eventually.of_forall fun z => by simp)

open Polynomial in
lemma graphDivision {a : Cn n} {b : Cn (n+1)} (k : base b = a)
    (r : germRing a) (hr : germValue a r = b (Fin.last n))
    (p : germRing b) (hp : p.val = (fun z : Cn (n+1) => z (Fin.last n) : Germ (𝓝 b) ℂ))
    (g : germRing b) :
    ∃ q : germRing b, ∃ t : germRing a, g = (p - up k r) * q + up k t := by
  let c : Rn n := translateGerm a 0 r - ambientGerm (fun _ : Cn n => b (Fin.last n)) isOpen_univ ((holomorphicIff isOpen_univ).2 (differentiableOn_const _)) 0 (Set.mem_univ _)
  have hc : germValue 0 c = 0 := by
    simp only [c,map_sub,SpaceCharts.value_translate,hr]
    exact sub_self _
  have H : Distinguished (X - C c) 1 := by
    refine ⟨monic_X_sub_C _,natDegree_X_sub_C _,fun j hj => ?_⟩
    simp [Nat.lt_one_iff.mp hj,hc]
  obtain ⟨⟨q,R⟩,⟨hR,E⟩,_⟩ := weierstrassDivision _ (translateGerm b 0 g) le_rfl H
  change R.degree < ((1 : ℕ) : WithBot ℕ) at hR
  have h0 : R.natDegree = 0 := by
    by_cases h : R = 0
    · simp [h]
    exact Nat.lt_one_iff.mp ((natDegree_lt_iff_degree_lt h).mpr hR)
  change translateGerm b 0 g = evalLast n (X - C c) * q + evalLast n R at E
  have U (t : Rn n) : translateGerm 0 b (adjoinLast n t) = up k (translateGerm 0 a t) := by
    rcases t with ⟨_,w,_,rfl⟩
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun z => w (base (z-b+0))) =ᶠ[𝓝 b]
      (fun z => w (base z-a+0)) from Eventually.of_forall fun z => by
        rw [← k]; simp; rfl)
  have P : translateGerm 0 b (evalLast n (X - C c)) = p - up k r := by
    rw [map_sub,show evalLast n X = coordinateGerm (Fin.last n) from eval₂_X _ _,
      show evalLast n (C c) = adjoinLast n c from eval₂_C _ _,map_sub,U]
    unfold c
    rw [map_sub,SpaceCharts.translate_cancel,map_sub,sub_sub_eq_add_sub]
    apply congrArg (· - up k r)
    apply Subtype.ext
    rw [Subring.coe_add,hp]
    exact Germ.coe_eq.mpr (show (fun z => (z-b+0) (Fin.last n) + b (Fin.last n)) =ᶠ[𝓝 b]
      (fun z => z (Fin.last n)) from Eventually.of_forall fun z => by simp)
  refine ⟨translateGerm 0 b q,translateGerm 0 a (R.coeff 0),?_⟩
  rw [eq_C_of_natDegree_eq_zero h0, show evalLast n (C _) = adjoinLast n (R.coeff 0)
    from eval₂_C _ _] at E
  have L := congrArg (translateGerm 0 b) E
  rwa [SpaceCharts.translate_cancel,map_add,map_mul,P,U] at L

lemma graphKernel {a : Cn n} {b : Cn (n+1)} (hf : HolomorphicOn f V)
    (ha : a ∈ V) (h : graph f a = b)
    {R : Type u} [Ring R] (π : germRing a →+* R)
    (E : Fin m → germRing a)
    (K : ∀ g, π g = 0 ↔ g ∈ Ideal.span (Set.range E))
    (D : Fin (m+1) → germRing b)
    (L : (D (Fin.last m)).val =
      (fun z : Cn (n+1) => z (Fin.last n) - f (base z) : Germ (𝓝 b) ℂ))
    (B : ∀ i, D i.castSucc = up (show base b = a by rw [← h,bg]) (E i))
    (g : germRing b) :
    π (down hf ha h g) = 0 ↔ g ∈ Ideal.span (Set.range D) := by
  have k : base b = a := by rw [← h,bg]
  let r := ambientGerm f V.isOpen hf a ha
  let p := ambientGerm (fun z : Cn (n+1) => z (Fin.last n)) isOpen_univ
    ((holomorphicIff isOpen_univ).2 (by fun_prop)) b (Set.mem_univ _)
  have hr : germValue a r = b (Fin.last n) := by
    change f a = _; rw [← h,gl]
  have el : D (Fin.last m) = p - up k r := Subtype.ext L
  have dl : down hf ha h (D (Fin.last m)) = 0 := by
    rw [el,map_sub,du,sub_eq_zero]
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun z => graph f z (Fin.last n)) =ᶠ[𝓝 a] f from
      Eventually.of_forall (gl f))
  let I := Ideal.span (Set.range D)
  constructor
  · obtain ⟨q,t,rfl⟩ := graphDivision k r hr p rfl g
    rw [← el,map_add,map_mul,dl,zero_mul,zero_add,du,K]
    intro ht
    have H : Ideal.span (Set.range E) ≤ Ideal.comap (up k) I := by
      rw [Ideal.span_le]
      rintro _ ⟨i,rfl⟩
      change up k (E i) ∈ I
      rw [← B]
      exact Ideal.subset_span (Set.mem_range_self _)
    exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (Set.mem_range_self _))) (H ht)
  · suffices I ≤ RingHom.ker (π.comp (down hf ha h)) from fun hg => this hg
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change π (down hf ha h (D i)) = 0
    induction i using Fin.lastCases with
    | last => rw [dl,map_zero]
    | cast j => rw [B,du,K]; exact Ideal.subset_span (Set.mem_range_self _)

lemma graphSections (e : AnalyticChart A.toLocalComplexSheaf n) {D : Opens X}
    (i : D ≤ e.domain) (hf : HolomorphicOn f V)
    (hv : ∀ y : D, e.coord ⟨y.val,i y.property⟩ ∈ V)
    (U : Opens (Cn (n+1))) (p : Cn (n+1) → ℂ) (hp : HolomorphicOn p U)
    (x : D) (hx : graph f (e.coord ⟨x.val,i x.property⟩) ∈ U) :
    ∃ (W : Opens X) (h : W ≤ D) (s : Scalars A.ring W), x.val ∈ W ∧
      ∀ y : W, ∃ hy : graph f (e.coord ⟨y.val,i (h y.property)⟩) ∈ U,
        germ A.ring.obj W y.val y.property s =
          e.proj ⟨y.val,i (h y.property)⟩
            (down hf (hv ⟨y.val,h y.property⟩) rfl (ambientGerm p U.isOpen hp _ hy)) := by
  let T : Opens (Cn n) := ⟨(V : Set _) ∩ graph f ⁻¹' (U : Set _),
    (dg hf).continuousOn.isOpen_inter_preimage V.isOpen U.isOpen⟩
  have H : HolomorphicOn (p ∘ graph f) T := (holomorphicIff T.isOpen).2
    ((powerDifferentiable hp).comp ((dg hf).mono Set.inter_subset_left) fun z hz => hz.2)
  obtain ⟨W,j,s,hw,hs⟩ := e.sections T _ H ⟨x.val,i x.property⟩ ⟨hv x,hx⟩
  let k : W ⊓ D ⟶ W := Opens.infLELeft _ _
  refine ⟨W ⊓ D,inf_le_right,A.ring.obj.map k.op s,⟨hw,x.property⟩,fun y => ?_⟩
  obtain ⟨hy,he⟩ := hs (k y)
  refine ⟨hy.2,?_⟩
  rw [germ_res_apply]
  exact he

def LocalChart (A : ComplexSpace X) (F : Fin n → GlobalHolomorphic A) (W : Set X) (x : X) :=
  ∃ e : AnalyticChart A.toLocalComplexSheaf n,
    x ∈ e.domain ∧ (∀ z ∈ e.ambient, ∀ j, ‖z j‖ < 1) ∧
    (e.domain : Set X) = W ∩ tupleValue A F ⁻¹' (e.ambient : Set (Cn n)) ∧
    (∀ y, e.coord y = tupleValue A F y.val) ∧
    ∀ (y : e.domain) (j : Fin n), ∃ g : germRing (e.coord y),
      g.val = ((fun z : Cn n => z j) : Germ (𝓝 (e.coord y)) ℂ) ∧
      e.proj y g = globalGerm A (F j) y.val

def addCoord (F : Fin n → GlobalHolomorphic A) (s : GlobalHolomorphic A) :
    Fin (n+1) → GlobalHolomorphic A := Fin.snoc F s

lemma baseTuple (F : Fin n → GlobalHolomorphic A) (s : GlobalHolomorphic A) (x : X) :
    base (tupleValue A (addCoord F s) x) = tupleValue A F x := by
  ext; simp [base,tupleValue,addCoord]

lemma graphChart {F : Fin n → GlobalHolomorphic A} {W : Set X} {x : X}
    (H : LocalChart A F W x) (s : GlobalHolomorphic A)
    (hs : ∀ y ∈ W, ‖globalValue A s y‖ < 1) :
    LocalChart A (addCoord F s) W x := by
  obtain ⟨e,hx,hb,he,ec,ep⟩ := H
  obtain ⟨V,f,hf,D,i,hd,H⟩ := liftSection e ⟨x,hx⟩ s
  let a : D → e.domain := fun y => ⟨y.val,i y.property⟩
  have hv (y : D) : e.coord (a y) ∈ V := (H y).choose
  obtain ⟨T,ot,et⟩ := e.embedding.isInducing.isOpen_iff.mp
    (D.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  have ht (y : e.domain) : e.coord y ∈ T ↔ y.val ∈ D := Set.ext_iff.mp et y
  let U : Opens (Cn (n+1)) := ⟨base ⁻¹' ((e.ambient : Set _) ∩ T ∩ (V : Set _)) ∩
    {z | ‖z (Fin.last n)‖ < 1}, (((e.ambient.isOpen.inter ot).inter V.isOpen).preimage
      db.continuous).inter (isOpen_lt (by fun_prop) continuous_const)⟩
  let b : D → Cn (n+1) := fun y => graph f (e.coord (a y))
  have ba (y : D) : base (b y) = e.coord (a y) := bg _ _
  have ew (y : e.domain) : y.val ∈ W := ((Set.ext_iff.mp he y.val).mp y.property).1
  have bi (y : D) : b y ∈ U := by
    refine ⟨?_,?_⟩
    · change base (b y) ∈ ((e.ambient : Set _) ∩ T ∩ (V : Set _))
      rw [ba]
      exact ⟨⟨e.inside _,(ht _).mpr y.property⟩,hv y⟩
    · change ‖graph f _ _‖ < _
      rw [gl,← (H y).choose_spec.2]
      exact hs _ (ew (a y))
  have emb : IsEmbedding b := by
    have ca : Continuous a := continuous_subtype_val.subtype_mk _
    have ea : IsEmbedding a := IsEmbedding.of_comp ca continuous_subtype_val
      IsEmbedding.subtypeVal
    apply IsEmbedding.of_comp ((dg hf).continuousOn.comp_continuous
      (e.embedding.continuous.comp ca) hv) db.continuous
    change IsEmbedding (base ∘ b)
    rw [show base ∘ b = e.coord ∘ a from funext ba]
    exact e.embedding.comp ea
  let E : Fin (e.count+1) → Cn (n+1) → ℂ :=
    Fin.snoc (fun j => e.eqn j ∘ base) (fun z => z (Fin.last n) - f (base z))
  have hol (j) : HolomorphicOn (E j) U := by
    apply (holomorphicIff U.isOpen).2
    induction j using Fin.lastCases with
    | last =>
      simp only [E,Fin.snoc_last]
      exact (show DifferentiableOn ℂ (fun z : Cn (n+1) => z (Fin.last n)) U by
        fun_prop).sub ((powerDifferentiable hf).comp db.differentiableOn fun z hz => hz.1.2)
    | cast j =>
      simp only [E,Fin.snoc_castSucc]
      exact (powerDifferentiable (e.holo j)).comp db.differentiableOn fun z hz => hz.1.1.1
  have im : Set.range b = {z | z ∈ U ∧ ∀ j, E j z = 0} := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨bi y,fun j => ?_⟩
      induction j using Fin.lastCases with
      | last => simp [E,b]
      | cast j =>
        simp only [E,Fin.snoc_castSucc,Function.comp_apply,ba]
        exact (show e.coord (a y) ∈ {z | z ∈ e.ambient ∧ ∀ j, e.eqn j z = 0} from
          e.image ▸ Set.mem_range_self _).2 j
    · rintro ⟨hz,hj⟩
      have m : base z ∈ Set.range e.coord := by
        rw [e.image]
        exact ⟨hz.1.1.1,fun j => by simpa [E] using hj j.castSucc⟩
      obtain ⟨y,hy⟩ := m
      have yd : y.val ∈ D := (ht y).mp (hy.symm ▸ hz.1.1.2)
      refine ⟨⟨y.val,yd⟩,?_⟩
      change graph f (e.coord y) = z
      rw [hy]
      ext j
      induction j using Fin.lastCases with
      | last => rw [gl]; exact (sub_eq_zero.mp (by simpa [E] using hj (Fin.last e.count))).symm
      | cast j => simp [graph,base]
  let π := fun y : D => (e.proj (a y)).comp (down hf (hv y) rfl)
  have onto (y : D) : Function.Surjective (π y) := by
    intro t
    obtain ⟨g,rfl⟩ := e.onto (a y) t
    exact ⟨up (ba y) g,congrArg (e.proj _) (du hf (hv y) rfl (ba y) g)⟩
  have K (y : D) (g : germRing (b y)) : π y g = 0 ↔ g ∈ Ideal.span (Set.range fun j =>
      ambientGerm (E j) U.isOpen (hol j) (b y) (bi y)) := by
    apply graphKernel hf (hv y) rfl (e.proj (a y)) _ (e.kernel (a y))
    · change (E (Fin.last e.count) : Germ (𝓝 (b y)) ℂ) = _
      simp [E]
    · intro j
      apply Subtype.ext
      change (E j.castSucc : Germ (𝓝 (b y)) ℂ) = (e.eqn j ∘ base : Germ (𝓝 (b y)) ℂ)
      simp [E]
  have C (y : D) (c : ℂ) (g : germRing (b y))
      (hg : g.val = ((fun _ : Cn (n+1) => c) : Germ (𝓝 (b y)) ℂ)) :
      π y g = germ A.ring.obj D y.val y.property (A.scalar D c) := by
    rw [scalarGerm,← scalarGerm A e.domain _ (a y).property]
    apply e.constants
    change g.val.compTendsto (graph f) ((dg hf).continuousOn.continuousAt (V.isOpen.mem_nhds (hv y))).tendsto = _
    rw [hg]; rfl
  let d : AnalyticChart A.toLocalComplexSheaf (n+1) :=
    ⟨D,b,emb,U,_,E,hol,im,bi,π,onto,K,C,graphSections e i hf hv⟩
  refine ⟨d,hd,?_,?_,?_,?_⟩
  · intro z hz j
    induction j using Fin.lastCases with
    | last => exact hz.2
    | cast j => exact hb (base z) hz.1.1.1 j
  · ext y
    constructor
    · intro hy
      have eq : b ⟨y,hy⟩ = tupleValue A (addCoord F s) y := by
        ext j
        induction j using Fin.lastCases with
        | last => simpa [b,tupleValue,addCoord] using (H ⟨y,hy⟩).choose_spec.2.symm
        | cast j => simp [b,graph,ec,tupleValue,addCoord,a]
      exact ⟨ew (a ⟨y,hy⟩),show tupleValue A (addCoord F s) y ∈ U from eq ▸ bi ⟨y,hy⟩⟩
    · rintro ⟨yw,yu⟩
      have z : tupleValue A F y ∈ (e.ambient : Set _) ∩ T := by
        rw [← baseTuple F s]; exact yu.1.1
      have ye : y ∈ e.domain := (Set.ext_iff.mp he y).mpr ⟨yw,z.1⟩
      exact (ht ⟨y,ye⟩).mp (by rw [ec]; exact z.2)
  · intro y
    change b y = _
    ext j
    induction j using Fin.lastCases with
    | last => simpa [b,tupleValue,addCoord] using (H y).choose_spec.2.symm
    | cast j => simp [b,graph,ec,tupleValue,addCoord,a]
  · intro y j
    let g := ambientGerm (fun z : Cn (n+1) => z j) isOpen_univ
      ((holomorphicIff isOpen_univ).2 (by fun_prop)) (b y) (Set.mem_univ _)
    refine ⟨g,rfl,?_⟩
    change e.proj (a y) (down hf (hv y) rfl g) = _
    unfold g
    induction j using Fin.lastCases with
    | last =>
      simp only [addCoord,Fin.snoc_last]
      refine Eq.trans (congrArg (e.proj (a y)) ?_) (H y).choose_spec.1.symm
      apply Subtype.ext
      exact Germ.coe_eq.mpr (show (fun z => graph f z (Fin.last n)) =ᶠ[𝓝 _] f from
        Eventually.of_forall (gl f))
    | cast j =>
      simp only [addCoord,Fin.snoc_castSucc]
      obtain ⟨p,hp,hq⟩ := ep (a y) j
      refine Eq.trans (congrArg (e.proj (a y)) ?_) hq
      apply Subtype.ext
      rw [hp]
      exact Germ.coe_eq.mpr (show (fun z => graph f z j.castSucc) =ᶠ[𝓝 _] (fun z => z j) from
        Eventually.of_forall fun z => by simp [graph])



abbrev Disk (n : ℕ) := {z : Cn n // ∀ j, ‖z j‖ < 1}

lemma graphEmbedding {F : Fin n → GlobalHolomorphic A} {W : Set X}
    (H : PolydiskEmbedding A F W) (s : GlobalHolomorphic A)
    (hs : ∀ y ∈ W, ‖globalValue A s y‖ < 1) :
    PolydiskEmbedding A (addCoord F s) W := by
  obtain ⟨p,hp,ep,kp,cp⟩ := H
  let q : W → Disk (n+1) := fun x => ⟨tupleValue A (addCoord F s) x.val,by
    intro j
    induction j using Fin.lastCases with
    | last => simpa [tupleValue,addCoord] using hs x.val x.property
    | cast j =>
      have h := (p x).property j
      rw [hp] at h
      simpa [tupleValue,addCoord] using h⟩
  let r : Disk (n+1) → Disk n := fun z => ⟨base z.val,fun j => z.property j.castSucc⟩
  have cr : Continuous r := (db.continuous.comp continuous_subtype_val).subtype_mk _
  have cq : Continuous q := (continuous_pi fun j =>
    (cont (A := A) (addCoord F s j)).comp continuous_subtype_val).subtype_mk _
  have eq : r ∘ q = p := funext fun x => Subtype.ext ((baseTuple _ _ _).trans (hp x).symm)
  have kq (K : Set (Disk (n+1))) (hk : IsCompact K) : IsCompact (q ⁻¹' K) := by
    apply (kp _ (hk.image cr)).of_isClosed_subset (hk.isClosed.preimage cq)
    intro x hx
    exact ⟨q x,hx,congrFun eq x⟩
  have proper : IsProperMap q := isProperMap_iff_isCompact_preimage.mpr ⟨cq,fun {_} => kq _⟩
  refine ⟨q,fun _ => rfl,.of_continuous_injective_isClosedMap cq ?_ proper.isClosedMap,
    kq,fun x hx => graphChart (cp x hx) s hs⟩
  exact (show Function.Injective (r ∘ q) from eq.symm ▸ ep.injective).of_comp


lemma small (t : PolyhedralStage A) (s : GlobalHolomorphic A) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ∈ t.V, ‖globalValue A (A.scalar ⊤ c * s) x‖ < 1 := by
  obtain ⟨M,H⟩ := t.compactV.exists_bound_of_continuousOn (cont (A := A) s).continuousOn
  let R := |M| + 1
  have pos : 0 < R := by unfold R; positivity
  refine ⟨(R : ℂ)⁻¹,inv_ne_zero (Complex.ofReal_ne_zero.mpr pos.ne'),fun x hx => ?_⟩
  obtain ⟨_,e,hx'⟩ := A.cover x
  obtain ⟨v,_,hc,hv⟩ := residue e ⟨x,hx'⟩
  rw [← hv,show globalGerm A (A.scalar ⊤ (R : ℂ)⁻¹ * s) x =
      globalGerm A (A.scalar ⊤ (R : ℂ)⁻¹) x * globalGerm A s x from
        map_mul (germ A.ring.obj ⊤ x trivial).hom _ _,map_mul,hc,hv,norm_mul,norm_inv,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,inv_mul_lt_iff₀ pos,mul_one]
  exact lt_of_le_of_lt ((H x (subset_closure hx)).trans (le_abs_self M))
    (lt_add_one _)

def append (t : PolyhedralStage A) (s : GlobalHolomorphic A)
    (h : ∀ y ∈ t.V, ‖globalValue A s y‖ < 1) : PolyhedralStage A where
  V := t.V
  W := t.W
  n := t.n+1
  F := addCoord t.F s
  openV := t.openV
  openW := t.openW
  inside := t.inside
  compactV := t.compactV
  compactW := t.compactW
  cut := by
    rw [t.cut]
    ext y
    constructor
    · rintro ⟨hy,hj⟩
      refine ⟨hy,fun j => ?_⟩
      induction j using Fin.lastCases with
      | last => simpa [tupleValue,addCoord] using h y hy
      | cast j => simpa [tupleValue,addCoord] using hj j
    · rintro ⟨hy,hj⟩
      exact ⟨hy,fun j => by simpa [tupleValue,addCoord] using hj j.castSucc⟩
  boundary := by
    intro y hy
    obtain ⟨j,hj⟩ := t.boundary y hy
    exact ⟨j.castSucc,by simpa [tupleValue,addCoord] using hj⟩
  embedding := graphEmbedding t.embedding s (fun _ hy => h _ (t.inside (subset_closure hy)))

lemma retain (t : PolyhedralStage A) (F : Fin n → GlobalHolomorphic A) :
    ∃ r : PolyhedralStage A, r.W = t.W ∧
      ∃ i : Fin n ↪ Fin r.n, ∃ c : Fin n → ℂ,
        ∀ j, c j ≠ 0 ∧ r.F (i j) = A.scalar ⊤ (c j) * F j := by
  induction n with
  | zero => exact ⟨t,rfl,⟨Fin.elim0,fun j => Fin.elim0 j⟩,Fin.elim0,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨r,hr,i,c,hc⟩ := ih (fun j => F j.castSucc)
    obtain ⟨d,hd,H⟩ := small r (F (Fin.last n))
    let k := i.trans Fin.castSuccEmb
    have hk : Fin.last r.n ∉ Set.range k := by
      rintro ⟨j,eq⟩
      exact Fin.castSucc_ne_last (i j) eq
    refine ⟨append r _ H,hr,Fin.Embedding.snoc k hk,Fin.snoc c d,fun j => ?_⟩
    induction j using Fin.lastCases with
    | last =>
      have eq : Fin.Embedding.snoc k hk (Fin.last n) = Fin.last r.n := Fin.Embedding.snoc_last
      erw [eq]
      simp [append,addCoord,hd]
    | cast j =>
      have eq : Fin.Embedding.snoc k hk j.castSucc = (i j).castSucc := Fin.Embedding.snoc_castSucc
      erw [eq]
      simpa [append,addCoord] using hc j


lemma subsetHull (A : ComplexSpace X) {K : Set X} (h : IsCompact K) :
    K ⊆ A.holomorphicHull K := by
  intro x hx
  exact ⟨⟨x,hx⟩,fun s => le_csSup (h.bddAbove_image (cont (A := A) s).norm.continuousOn)
    ⟨x,hx,rfl⟩⟩

lemma stage (poly : Expected.polyhedron.{u}) (A : ComplexSpace X) (h : IsStein A)
    (K : Set X) (hk : IsCompact K) : ∃ t : PolyhedralStage A, K ⊆ t.W := by
  have hc := h.2.2.1 K hk
  have eq : A.holomorphicHull K = A.holomorphicHull (A.holomorphicHull K) := by
    refine Set.Subset.antisymm (subsetHull A hc) ?_
    rintro x ⟨⟨y,hy⟩,H⟩
    refine ⟨hy.1,fun s => (H s).trans (csSup_le (Set.Nonempty.image _ ⟨y,hy⟩) ?_)⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hz.2 s
  obtain ⟨V,W,n,F,ov,ow,kw,wv,cv,_,cut,b,e⟩ :=
    poly A h _ Set.univ hc eq isOpen_univ (Set.subset_univ _)
  exact ⟨⟨V,W,n,F,ov,ow,wv,cv,cv.of_isClosed_subset isClosed_closure
    (wv.trans subset_closure),cut,b,e⟩,(subsetHull A hk).trans kw⟩

theorem polyExhaustion_conditional.{v} :
    Expected.polyhedron.{v} → Expected.polyExhaustion.{v} := by
  intro poly X A h
  let := h.1
  let := h.2.1
  let := SpaceCharts.compactCharts A
  obtain ⟨t,ht⟩ := stage poly A h _ (isCompact_compactCovering X 0)
  have nextStage (j : ℕ) (s : PolyhedralStage A) :
      ∃ r : PolyhedralStage A, s.Extends r ∧ compactCovering X (j+1) ⊆ r.W := by
    obtain ⟨u,hu⟩ := stage poly A h _ (s.compactW.union (isCompact_compactCovering X (j+1)))
    obtain ⟨r,hr,H⟩ := retain u s.F
    rw [← hr] at hu
    exact ⟨r,⟨Set.subset_union_left.trans hu,H⟩,Set.subset_union_right.trans hu⟩
  let S : ℕ → PolyhedralStage A := Nat.rec t (fun j s => (nextStage j s).choose)
  have step (j : ℕ) : (S j).Extends (S (j+1)) ∧ compactCovering X (j+1) ⊆ (S (j+1)).W :=
    (nextStage j (S j)).choose_spec
  refine ⟨S,Set.eq_univ_of_forall fun x => ?_,fun j => (step j).1⟩
  obtain ⟨j,hj⟩ := exists_mem_compactCovering x
  apply Set.mem_iUnion.mpr
  cases j with
  | zero => exact ⟨0,ht hj⟩
  | succ j => exact ⟨j+1,(step j).2 hj⟩

end FourVolumes.AN05.PolyExhaustion

universe v8_closure_3911d5e757833da1_u0
theorem _root_.«FourVolumes».«AN05».«PolyExhaustion».«polyExhaustion» : _root_.«FourVolumes».«AN05».«Expected».«polyExhaustion».{v8_closure_3911d5e757833da1_u0} :=
  @_root_.«FourVolumes».«AN05».«PolyExhaustion».«polyExhaustion_conditional».{v8_closure_3911d5e757833da1_u0} (@_root_.«FourVolumes».«AN05».«Polyhedron».«polyhedron».{v8_closure_3911d5e757833da1_u0})
