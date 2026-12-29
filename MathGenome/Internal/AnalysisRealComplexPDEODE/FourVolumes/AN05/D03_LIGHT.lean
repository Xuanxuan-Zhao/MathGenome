import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D03_LIGHT
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RankPieces
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CutFibers
noncomputable section
open CategoryTheory TopologicalSpace Topology Filter Set TopCat.Presheaf
namespace FourVolumes.AN05
namespace Light
open GermGeometry Drop
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable {k d m n : ℕ} {a : Cn k}

section Transport
variable {b : Cn k} (e : Cn k ≃ Cn k) (de : Differentiable ℂ e)
  (he : e b = a) (di : Differentiable ℂ e.symm)
include de he di
lemma branchMap {F S : AnalyticSetGerm a} (h : GermBranch F S) :
    GermBranch (changeGerm e de he F) (changeGerm e de he S) := by
  refine ⟨changeIrred e de he di h.1,changeMono e de he h.2.1,?_⟩
  intro U hu su uf
  have hi := e.symm_apply_eq.mpr he.symm
  have l := changeMono e.symm di hi su
  have r := changeMono e.symm di hi uf
  rw [changeBack e de he di] at l r
  have eq := h.2.2 _ (changeIrred e.symm di hi de hu) l r
  rw [← eq]
  exact (changeBack e.symm di hi de U).symm
end Transport

local notation "tr" a => Equiv.addRight a
private lemma forward (a : Cn k) : Differentiable ℂ (tr a) :=
  differentiable_id.add (differentiable_const a)
private lemma backward (a : Cn k) : Differentiable ℂ (tr a).symm :=
  differentiable_id.sub (differentiable_const a)

lemma containing {S F : AnalyticSetGerm a} (irr : IrreducibleGerm S) (le : S ≤ F) :
    ∃ T, GermBranch F T ∧ S ≤ T := by
  have h := (uniqueBranches (changeGerm (tr a) (forward a) (zero_add a) F)).1
  obtain ⟨T,ht,st⟩ := containsMember h.1 h.2.1
    ((primeIff _).mp (changeIrred (tr a) (forward a) (zero_add a) (backward a) irr))
    (changeMono (tr a) (forward a) (zero_add a) le)
  have hi := (tr a).symm_apply_eq.mpr (zero_add a).symm
  have u := branchMap (tr a).symm (backward a) hi (forward a) ht
  have v := changeMono (tr a).symm (backward a) hi st
  rw [changeBack (tr a) (forward a) (zero_add a) (backward a)] at u v
  exact ⟨_,u,v⟩

lemma dimension {S : AnalyticSetGerm a} (irr : IrreducibleGerm S) :
    ∃ d, GermDimension S d := by
  obtain ⟨d,_,hd,_⟩ := connectedRegularRepresentatives _
    (changeIrred (tr a) (forward a) (zero_add a) (backward a) irr)
  have p := changeDimension (tr a).symm (backward a)
    ((tr a).symm_apply_eq.mpr (zero_add a).symm) (forward a) hd
  rw [changeBack (tr a) (forward a) (zero_add a) (backward a)] at p
  exact ⟨d,p⟩

private def repSet (T : OriginGerm k) := T.property.choose_spec.choose
private lemma repSet_spec (T : OriginGerm k) : RepresentsGerm T (repSet T) :=
  T.property.choose_spec.choose_spec.2.2

lemma branchNearbyZero {F S : OriginGerm k} (hs : GermBranch F S) (hd : GermDimension S d) :
    d ∈ NearbyRegularDimensions F := by
  let B := {T | GermBranch F T}
  have h := (uniqueBranches F).1
  have r := (lub_iff_union h.1 repSet (fun T _ => repSet_spec T)).mp h.2.1
  refine ⟨_,r,?_⟩
  have f := RP.avoid dimensionDrop (repSet_spec S) hs hd (repSet '' (B \ {S}))
    ((h.1.sdiff).image _) (by
      rintro _ ⟨T,⟨ht,ne⟩,rfl⟩
      exact ⟨T,repSet_spec T,ht,ne⟩)
  apply f.mono
  intro x hx
  apply RP.regTransfer hx.1
  filter_upwards [hx.2] with y hy
  refine ⟨fun ys => mem_biUnion (show S ∈ B from hs) ys,?_⟩
  intro yu
  obtain ⟨T,ht,yt⟩ := mem_iUnion₂.mp yu
  by_cases eq : T = S
  · exact eq ▸ yt
  · exact (hy (mem_sUnion.mpr ⟨_,⟨T,⟨ht,eq⟩,rfl⟩,yt⟩)).elim

lemma branchNearby {F S : AnalyticSetGerm a} (hs : GermBranch F S) (hd : GermDimension S d) :
    d ∈ NearbyRegularDimensions F := by
  have h := branchNearbyZero (branchMap (tr a) (forward a) (zero_add a) (backward a) hs)
    (changeDimension (tr a) (forward a) (zero_add a) (backward a) hd)
  have p := changeNearby (tr a).symm (backward a)
    ((tr a).symm_apply_eq.mpr (zero_add a).symm) (forward a) _ h
  rw [changeBack (tr a) (forward a) (zero_add a) (backward a)] at p
  exact p

lemma finiteDims (F : AnalyticSetGerm a) : (NearbyRegularDimensions F).Finite := by
  apply (finite_Iic k).subset
  rintro j ⟨Z,_,h⟩
  obtain ⟨x,r⟩ := h.exists
  have H : HolomorphicMapOn (id : Cn k → Cn k) univ :=
    (holomorphicMapIff isOpen_univ).mpr differentiable_id.differentiableOn
  exact dimLE r (show ReducedRegularAt univ x k from
    ⟨trivial,univ,univ,id,id,trivial,H,H,fun _ _ => trivial,
      fun _ _ => ⟨trivial,trivial⟩,fun _ _ => rfl,fun _ _ => rfl⟩)
    (.of_forall fun _ _ => trivial)

def Bound (F : AnalyticSetGerm a) (n : ℕ) : Prop :=
  ∀ S, GermBranch F S → ∀ j, GermDimension S j → j ≤ n

lemma isolatedZero {F : OriginGerm k} {Z : Set (Cn k)} (r : RepresentsGerm F Z)
    (bd : Bound F 0) : ∀ᶠ y in 𝓝 (0 : Cn k), y ∈ Z → y = 0 := by
  have h := (uniqueBranches F).1
  have u := (lub_iff_union h.1 repSet (fun T _ => repSet_spec T)).mp h.2.1
  have p : ∀ᶠ y in 𝓝 (0 : Cn k), ∀ T ∈ {T | GermBranch F T}, y ∈ repSet T → y = 0 := by
    apply (eventually_all_finite h.1).mpr
    intro T ht
    change GermBranch F T at ht
    obtain ⟨j,⟨b,⟨q⟩⟩,hd,_⟩ := connectedRegularRepresentatives T ht.1
    have eq := Nat.eq_zero_of_le_zero (bd T ht j hd)
    subst j
    obtain ⟨N,hn,fin⟩ := finiteNear q le_rfl (repSet_spec T)
    have ff : (N ∩ repSet T).Finite := (fin 0).subset fun x hx =>
      ⟨hx,Subsingleton.elim (Sheets.base b x) 0⟩
    filter_upwards [hn,(ff.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds
      (show (0 : Cn k) ∈ ((N ∩ repSet T) \ {0})ᶜ from fun z => z.2 rfl)] with y hy hz yt
    exact Classical.byContradiction fun ne => hz ⟨⟨hy,yt⟩,ne⟩
  filter_upwards [p,Germ.coe_eq.mp (r.trans u.symm)] with y hy eq yz
  obtain ⟨T,ht,yt⟩ := mem_iUnion₂.mp (eq.mp yz)
  exact hy T ht yt

lemma isolated {F : AnalyticSetGerm a} {Z : Set (Cn k)} (r : RepresentsGerm F Z)
    (bd : Bound F 0) : ∀ᶠ y in 𝓝 a, y ∈ Z → y = a := by
  have hi := (tr a).symm_apply_eq.mpr (zero_add a).symm
  have p : RepresentsGerm (changeGerm (tr a) (forward a) (zero_add a) F) ((tr a) ⁻¹' Z) := by
    unfold RepresentsGerm at *
    simp only [changeGerm]
    rw [← r]
    rfl
  have q := isolatedZero p (by
    intro S hs j hd
    have u := branchMap (tr a).symm (backward a) hi (forward a) hs
    rw [changeBack (tr a) (forward a) (zero_add a) (backward a)] at u
    exact bd _ u j (changeDimension (tr a).symm (backward a) hi (forward a) hd))
  filter_upwards [(toward (tr a).symm (backward a) hi).eventually q] with y hy yz
  exact (tr a).symm.injective ((hy (by simpa using yz)).trans hi.symm)

variable {X : TopCat.{0}} {A : ComplexSpace X} {U : Opens X}
open SpaceCharts

lemma valueAt (e : AnalyticChart A.toLocalComplexSheaf k) (x : e.domain) :
    ∃ v : analyticStalk A.ring x.val →+* ℂ,
      (∀ g, v (e.proj x g) = germValue (e.coord x) g) ∧
      ∀ (W : Opens X) (h : x.val ∈ W) (s : Scalars A.ring W),
        sectionValue A s ⟨x.val,h⟩ = v (germ A.ring.obj W x.val h s) := by
  obtain ⟨v,_,hv,vc,vu,_⟩ := (chartAlgebra e x).2
  refine ⟨v,hv,?_⟩
  intro W h s
  let D := (A.cover x.val).choose_spec.choose
  let y : D.domain := ⟨x.val,(A.cover x.val).choose_spec.choose_spec⟩
  obtain ⟨w,_,hw,wc,wu,_⟩ := (chartAlgebra D y).2
  let t := germ A.ring.obj W x.val h s
  have eq : sectionValue A s ⟨x.val,h⟩ = w t :=
    (hw (D.onto y t).choose).symm.trans (congrArg w (D.onto y t).choose_spec)
  rw [eq]
  let c := w t
  let z := germ A.ring.obj D.domain x.val y.property (A.scalar D.domain c)
  have vz : v z = c := by
    have same : z = germ A.ring.obj e.domain x.val x.property (A.scalar e.domain c) := by
      unfold z
      have hm : x.val ∈ D.domain ⊓ e.domain := ⟨y.property,x.property⟩
      rw [← germ_res_apply A.ring.obj (homOfLE (show D.domain ⊓ e.domain ≤ D.domain from inf_le_left)) _ hm,
        ← germ_res_apply A.ring.obj (homOfLE (show D.domain ⊓ e.domain ≤ e.domain from inf_le_right)) _ hm,
        A.natural,A.natural]
    rw [same,vc]
  have zero : w (t - z) = 0 := by rw [map_sub,show w z = c from wc c,sub_self]
  have q := (vu _).mpr ((wu _).mp zero)
  rw [map_sub,vz] at q
  exact (sub_eq_zero.mp q).symm

def perturb (A : ComplexSpace X) (s : Scalars A.ring U) (b : GlobalHolomorphic A) :
    Scalars A.ring U := s + A.ring.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op b

lemma perturbValue (s : Scalars A.ring U) (b : GlobalHolomorphic A) (x : U) :
    sectionValue A (perturb A s b) x = sectionValue A s x + globalValue A b x.val := by
  obtain ⟨k,e,h⟩ := A.cover x.val
  obtain ⟨v,_,hv⟩ := valueAt (A := A) e ⟨x.val,h⟩
  change sectionValue A _ ⟨x.val,x.property⟩ = sectionValue A s ⟨x.val,x.property⟩ +
    sectionValue A (U := ⊤) b ⟨x.val,trivial⟩
  rw [hv,hv,hv,perturb,map_add,map_add,germ_res_apply]

lemma localLift (e : AnalyticChart A.toLocalComplexSheaf k) (x : e.domain)
    (hx : x.val ∈ U) (s : Scalars A.ring U) :
    ∃ (V : Opens (Cn k)) (f : Cn k → ℂ), e.coord x ∈ V ∧ HolomorphicOn f V ∧
      ∀ y : e.domain, e.coord y ∈ V → ∃ hy : y.val ∈ U,
        sectionValue A s ⟨y.val,hy⟩ = f (e.coord y) := by
  obtain ⟨D,f,hf,L,h,i,l,H⟩ := sectionExtension e x U hx s
  obtain ⟨S,o,r⟩ := e.embedding.isInducing.isOpen_iff.mp
    (L.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  refine ⟨⟨D ∩ S,D.isOpen.inter o⟩,f,⟨(H ⟨x.val,l⟩).choose,?_⟩,
    (holomorphicIff (D.isOpen.inter o)).mpr ((powerDifferentiable hf).mono inter_subset_left),?_⟩
  · change x ∈ e.coord ⁻¹' S
    rw [r]
    exact l
  intro y hy
  have p : y.val ∈ L := show y ∈ Subtype.val ⁻¹' (L : Set X) from r ▸
    (show y ∈ e.coord ⁻¹' S from hy.2)
  obtain ⟨_,eq⟩ := H ⟨y.val,p⟩
  obtain ⟨v,hv,ev⟩ := valueAt (A := A) e y
  refine ⟨i p,?_⟩
  rw [ev,eq,hv]
  rfl

lemma levelGerm (e : AnalyticChart A.toLocalComplexSheaf k) (x : e.domain)
    (hx : x.val ∈ U) (H : Fin m → Scalars A.ring U) (v : Cn m) :
    ∃ F : AnalyticSetGerm (e.coord x), RepresentsGerm F (chartLevel A H v e) := by
  choose V f hv hf he using fun i => localLift (A := A) e x hx (H i)
  obtain ⟨S,o,r⟩ := e.embedding.isInducing.isOpen_iff.mp
    (U.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
  let W := ((e.ambient : Set (Cn k)) ∩ S) ∩ ⋂ i, (V i : Set (Cn k))
  have ow : IsOpen W := (e.ambient.isOpen.inter o).inter (isOpen_iInter_of_finite fun i => (V i).isOpen)
  have xw : e.coord x ∈ W := by
    refine ⟨⟨e.inside x,?_⟩,mem_iInter.mpr hv⟩
    change x ∈ e.coord ⁻¹' S
    rw [r]
    exact hx
  let Z := chartLevel A H v e
  refine ⟨⟨((fun z => z ∈ Z) : Germ (𝓝 (e.coord x)) Prop),W,W ∩ Z,xw,
    ⟨ow,inter_subset_left,?_⟩,Germ.coe_eq.mpr ?_⟩,rfl⟩
  · intro z hz
    refine ⟨W,ow,hz,Subset.rfl,e.count+m,Fin.append e.eqn (fun i y => f i y - v i),?_,?_⟩
    · rw [Fin.forall_fin_add]
      simp only [Fin.append_left,Fin.append_right]
      refine ⟨fun i => (holomorphicIff ow).mpr ((powerDifferentiable (e.holo i)).mono
        (fun _ h => h.1.1)),fun i => (holomorphicIff ow).mpr ?_⟩
      exact ((powerDifferentiable (hf i)).mono (fun _ h => mem_iInter.mp h.2 i)).sub
        (differentiableOn_const _)
    intro y hy
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right,mem_inter_iff,hy,true_and,sub_eq_zero]
    constructor
    · rintro ⟨u,⟨hu,eq⟩,rfl⟩
      exact ⟨(show e.coord u ∈ {z | z ∈ e.ambient ∧ ∀ i, e.eqn i z = 0} by
        rw [← e.image]; exact mem_range_self u).2,
        fun i => (he i u (mem_iInter.mp hy.2 i)).choose_spec.symm.trans (eq i)⟩
    · rintro ⟨eq,ef⟩
      have yr : y ∈ range e.coord := by rw [e.image]; exact ⟨hy.1.1,eq⟩
      obtain ⟨u,rfl⟩ := yr
      have hu : u ∈ e.coord ⁻¹' S := hy.1.2
      rw [r] at hu
      exact ⟨u,⟨hu,fun i => (he i u (mem_iInter.mp hy.2 i)).choose_spec.trans (ef i)⟩,rfl⟩
  · filter_upwards [ow.mem_nhds xw] with y hy using propext (and_iff_right hy)

/-- Uniform dimension bound for all level germs through points of the domain. -/
def Levels (A : ComplexSpace X) (H : Fin m → Scalars A.ring U) (n : ℕ) : Prop :=
  ∀ (v : Cn m) (k : ℕ) (e : AnalyticChart A.toLocalComplexSheaf k)
    (x : e.domain) (hx : x.val ∈ U), (∀ i, sectionValue A (H i) ⟨x.val,hx⟩ = v i) →
    ∃ F : AnalyticSetGerm (e.coord x), RepresentsGerm F (chartLevel A H v e) ∧ Bound F n

lemma initial (dim : DimensionLE A n) (H : Fin 0 → Scalars A.ring U) : Levels A H n := by
  intro v k e x hx _
  refine ⟨ChartSetGerm e x,?_,?_⟩
  · obtain ⟨S,o,r⟩ := e.embedding.isInducing.isOpen_iff.mp
      (U.isOpen.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
    have h : x ∈ e.coord ⁻¹' S := by rw [r]; exact hx
    apply Germ.coe_eq.mpr
    filter_upwards [o.mem_nhds (show e.coord x ∈ S from h)] with y hy
    apply propext
    constructor
    · rintro ⟨z,_,rfl⟩
      exact mem_range_self z
    · rintro ⟨z,rfl⟩
      have hz : z ∈ e.coord ⁻¹' S := hy
      rw [r] at hz
      exact ⟨z,⟨hz,fun i => Fin.elim0 i⟩,rfl⟩
  · intro S hs j hd
    have p := branchNearby hs hd
    obtain ⟨l,hl⟩ := (finiteDims (ChartSetGerm e x)).isCompact.exists_isGreatest ⟨j,p⟩
    exact (hl.2 p).trans (dim x.val l ⟨k,e,x.property,hl⟩)

lemma step {H : Fin m → Scalars A.ring U} (old : Levels A H d)
    {s : Scalars A.ring U} {b : GlobalHolomorphic A} (cut : CutsFibers A H s b) :
    Levels A (Fin.cons (perturb A s b) H) (d-1) := by
  intro v k e x hx eq
  let w : Cn m := fun i => v i.succ
  have tailEq : ∀ i, sectionValue A (H i) ⟨x.val,hx⟩ = w i := by
    intro i
    simpa only [Fin.cons_succ] using eq i.succ
  obtain ⟨F,r,bd⟩ := old w k e x hx tailEq
  obtain ⟨G,t⟩ := levelGerm (A := A) e x hx (Fin.cons (perturb A s b) H) v
  have le : G ≤ F := by
    apply (RP.repLe t r).mpr
    apply Eventually.of_forall
    rintro _ ⟨y,⟨hy,ey⟩,rfl⟩
    exact ⟨y,⟨hy,fun i => by simpa only [Fin.cons_succ] using ey i.succ⟩,rfl⟩
  refine ⟨G,t,?_⟩
  intro S hs j hj
  by_cases hj0 : j = 0
  · omega
  obtain ⟨T,ht,st⟩ := containing hs.1 (hs.2.1.trans le)
  obtain ⟨l,hl⟩ := dimension ht.1
  have ld := bd T ht l hl
  rcases st.eq_or_lt with same | lt
  · subst T
    obtain ⟨_,Z,_,_,rz⟩ := S.property
    have sub := (RP.repLe (S := S) (Z := Z) rz t).mp hs.2.1
    have rep : RepresentsGerm S (Z ∩ chartLevel A (Fin.cons (perturb A s b) H) v e) := by
      unfold RepresentsGerm
      rw [← rz]
      exact Germ.coe_eq.mpr (sub.mono fun y h => propext ⟨And.left,fun z => ⟨z,h z⟩⟩)
    obtain ⟨y,hy,⟨_,z,hz,ec⟩,ne⟩ :=
      cut w k e x hx tailEq F S r ht j hj (Nat.pos_of_ne_zero hj0) _ rep (v 0)
    have same := e.embedding.injective ec
    subst z
    exact (ne (by simpa only [Fin.cons_zero,perturbValue] using hz.2 0)).elim
  · have := dimensionDrop T S ht.1 lt l hl j hj.1
    omega

lemma chooseTuple (cut : Expected.cutFibers) (stein : IsStein A) (dim : DimensionLE A n)
    (a : Fin m → Scalars A.ring U) :
    letI : TopologicalSpace (GlobalHolomorphic A) :=
      SectionTopology.canonical A (SheafOfModules.unit A.ring) ⊤
    ∀ N : Fin m → Set (GlobalHolomorphic A), (∀ i, N i ∈ 𝓝 0) →
      ∃ b : Fin m → GlobalHolomorphic A, (∀ i, b i ∈ N i) ∧
        Levels A (fun i => perturb A (a i) (b i)) (n-m) := by
  let : TopologicalSpace (GlobalHolomorphic A) :=
    SectionTopology.canonical A (SheafOfModules.unit A.ring) ⊤
  induction m with
  | zero =>
    intro N _
    exact ⟨0,fun i => Fin.elim0 i,initial dim _⟩
  | succ m ih =>
    intro N hN
    obtain ⟨b,hb,old⟩ := ih (fun i => a i.succ) (fun i => N i.succ) (fun i => hN i.succ)
    let H := fun i : Fin m => perturb A (a i.succ) (b i)
    have dense := cut A stein dim U H (a 0)
    obtain ⟨c,hc,good⟩ := mem_closure_iff_nhds.mp (dense 0) (N 0) (hN 0)
    refine ⟨Fin.cons c b,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hc
      | succ i => simpa using hb i
    · have eq : (fun i => perturb A (a i) ((Fin.cons c b : Fin (m+1) → GlobalHolomorphic A) i)) =
          Fin.cons (perturb A (a 0) c) H := by
        funext i
        cases i using Fin.cases <;> simp [H]
      rw [eq,← Nat.sub_sub]
      exact step old good

lemma discrete (a : Fin m → Scalars A.ring U) (b : Fin m → GlobalHolomorphic A)
    (h : Levels A (fun i => perturb A (a i) (b i)) 0) (v : Cn m) :
    DiscreteTopology {x : U // ∀ i, sectionValue A (a i) x + globalValue A (b i) x.val = v i} := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨k,e,hx⟩ := A.cover x.val.val
  let z : e.domain := ⟨x.val.val,hx⟩
  obtain ⟨F,r,bd⟩ := h v k e z x.val.property (fun i => by
    rw [perturbValue]
    exact x.property i)
  obtain ⟨D,sub,o,hd⟩ := mem_nhds_iff.mp (isolated r bd)
  let W := Subtype.val '' (e.coord ⁻¹' D)
  have ow : IsOpen W := e.domain.isOpen.isOpenMap_subtype_val _ (o.preimage e.embedding.continuous)
  let Y := {x : U // ∀ i, sectionValue A (a i) x + globalValue A (b i) x.val = v i}
  have eq : ({x} : Set Y) = (fun y : Y => y.val.val) ⁻¹' W := by
    ext y
    constructor
    · rintro rfl
      exact ⟨z,hd,rfl⟩
    · rintro ⟨w,hw,ey⟩
      have wy : w.val ∈ U := ey.symm ▸ y.val.property
      have eqw : (⟨w.val,wy⟩ : U) = y.val := Subtype.ext ey
      have same : e.coord w = e.coord z := sub hw ⟨w,⟨wy,fun i => by
        rw [perturbValue,eqw]
        exact y.property i⟩,rfl⟩
      exact Subtype.ext (Subtype.ext (ey.symm.trans (congrArg Subtype.val
        (e.embedding.injective same))))
  rw [eq]
  exact ow.preimage (continuous_subtype_val.comp continuous_subtype_val)

end Light

theorem perturbDiscreteFibers_conditional (cut : Expected.cutFibers) :
    Expected.perturbDiscreteFibers := by
  intro X A n stein dim U m nm a
  let : TopologicalSpace (GlobalHolomorphic A) :=
    SectionTopology.canonical A (SheafOfModules.unit A.ring) ⊤
  intro N hN
  rw [nhds_pi] at hN
  obtain ⟨I,_,V,hV,sub⟩ := Filter.mem_pi.mp hN
  obtain ⟨b,hb,h⟩ := Light.chooseTuple cut stein dim a V hV
  rw [Nat.sub_eq_zero_of_le nm] at h
  exact ⟨b,sub (fun i _ => hb i),Light.discrete a b h⟩

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«perturbDiscreteFibers» : _root_.«FourVolumes».«AN05».«Expected».«perturbDiscreteFibers» :=
  @_root_.«FourVolumes».«AN05».«perturbDiscreteFibers_conditional» (@_root_.«FourVolumes».«AN05».«cutFibers»)
