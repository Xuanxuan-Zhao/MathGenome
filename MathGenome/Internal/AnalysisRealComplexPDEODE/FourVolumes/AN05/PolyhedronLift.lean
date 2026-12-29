import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PolyhedronLift
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PolyExhaustion
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section
open TopologicalSpace Topology CategoryTheory Opposite Metric Set
universe u
namespace FourVolumes.AN05.PolyhedronLift
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
variable {X : TopCat.{u}} {A : ComplexSpace X} {n m : ℕ}

private lemma glueZero {R : Rings X} (F : Modules R) (P W N : Opens X)
    (h : (N : Set X) = (P : Set X) \ (W : Set X)) (l : N ≤ P)
    (f : Sections F W) : ∃ g : Sections F P,
    restrict F (inf_le_left : P ⊓ W ≤ P) g = restrict F inf_le_right f ∧
    restrict F l g = 0 := by
  let D : Bool → Opens X := fun b => cond b (P ⊓ W) N
  have d : ∀ b, D b ≤ P := by rintro (_|_); exact l; exact inf_le_left
  let v : ∀ b, Sections F (D b) := by
    rintro (_|_)
    · exact 0
    · exact restrict F inf_le_right f
  have cov : P ≤ iSup D := by
    intro x hx
    by_cases hw : x ∈ W
    · exact (le_iSup D true : D true ≤ _) (show x ∈ P ⊓ W from ⟨hx,hw⟩)
    · apply (le_iSup D false : D false ≤ _)
      change x ∈ (N : Set X)
      rw [h]
      exact ⟨hx,hw⟩
  have dis : N ⊓ (P ⊓ W) ≤ (⊥ : Opens X) := by
    intro x hx
    have hn : x ∈ (N : Set X) := hx.1
    rw [h] at hn
    exact (hn.2 hx.2.2).elim
  have uniq (V : Opens X) (hv : V ≤ ⊥) (a b : Sections F V) : a = b :=
    TopCat.Sheaf.eq_of_locally_eq' (underlying F) (fun _ : Empty => V) V
      (fun _ => 𝟙 _) (hv.trans bot_le) a b (fun i => nomatch i)
  obtain ⟨g,hg,_⟩ := (underlying F).existsUnique_gluing' D P (fun b => homOfLE (d b))
    cov v (by
      rintro (_|_) (_|_)
      · rfl
      · exact uniq _ dis _ _
      · exact uniq ((P ⊓ W) ⊓ N) (by rw [inf_comm]; exact dis) _ _
      · rfl)
  exact ⟨g,hg true,hg false⟩

private lemma cutRadii (i : Fin m ↪ Fin n) (c : Fin m → ℂ) (hc : ∀ j, c j ≠ 0)
    (a : ℝ) (ha : 0 < a) :
    ∃ r : Polyradius n, (∀ k, r.val k ≤ a) ∧
    (∀ z : Cn n, z ∈ closedPolydisc 0 r ↔
      (∀ k, ‖z k‖ ≤ a) ∧ ∀ j, ‖z (i j) / c j‖ ≤ a) ∧
    ∀ z : Cn n, z ∈ polydisc 0 r ↔
      (∀ k, ‖z k‖ < a) ∧ ∀ j, ‖z (i j) / c j‖ < a := by
  classical
  let d := Function.extend i (fun j => a * ‖c j‖) (fun _ => a)
  have din (j) : d (i j) = a * ‖c j‖ := i.injective.extend_apply _ _ j
  have dout (k) (hk : ¬ ∃ j, i j = k) : d k = a :=
    Function.extend_apply' _ _ _ hk
  have pos (k) : 0 < d k := by
    by_cases h : ∃ j, i j = k
    · obtain ⟨j,rfl⟩ := h
      rw [din]
      exact mul_pos ha (norm_pos_iff.mpr (hc j))
    · rwa [dout k h]
  refine ⟨⟨fun k => min a (d k),fun k => lt_min ha (pos k)⟩,fun k => min_le_left _ _,?_,?_⟩
  · intro z
    simp only [closedPolydisc,mem_ofPred_eq,Pi.zero_apply,sub_zero,le_min_iff]
    constructor
    · intro h
      refine ⟨fun k => (h k).1, fun j => ?_⟩
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hc j)),← din]
      exact (h _).2
    · rintro ⟨h,g⟩ k
      refine ⟨h k,?_⟩
      by_cases e : ∃ j, i j = k
      · obtain ⟨j,rfl⟩ := e
        rw [din,← div_le_iff₀ (norm_pos_iff.mpr (hc j)),← norm_div]
        exact g j
      · rw [dout k e]; exact h k
  · intro z
    simp only [polydisc,mem_ofPred_eq,Pi.zero_apply,sub_zero,lt_min_iff]
    constructor
    · intro h
      refine ⟨fun k => (h k).1, fun j => ?_⟩
      rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr (hc j)),← din]
      exact (h _).2
    · rintro ⟨h,g⟩ k
      refine ⟨h k,?_⟩
      by_cases e : ∃ j, i j = k
      · obtain ⟨j,rfl⟩ := e
        rw [din,← div_lt_iff₀ (norm_pos_iff.mpr (hc j)),← norm_div]
        exact g j
      · rw [dout k e]; exact h k

private lemma refineCharts (s t : PolyhedralStage A) (st : s.W ⊆ t.W)
    {K : Set X} (hk : IsCompact K) (ks : K ⊆ s.W)
    {D : Set (Cn t.n)} (od : IsOpen D) (kd : tupleValue A t.F '' K ⊆ D) :
    Refines s t K D := by
  classical
  let T := tupleValue A t.F
  obtain ⟨_,_,_,_,charts⟩ := t.embedding
  have localDisk (x : K) : ∃ b : Set (Cn t.n), IsOpen b ∧ T x.val ∈ b ∧
      (∃ a r, b = polydisc a r) ∧ closure b ⊆ D ∧
      t.W ∩ T ⁻¹' closure b ⊆ s.W ∧
      ∃ e : AnalyticChart A.toLocalComplexSheaf t.n,
        closure b ⊆ (e.ambient : Set _) ∧
        (e.domain : Set X) = t.W ∩ T ⁻¹' (e.ambient : Set _) ∧
        ∀ y, e.coord y = T y.val := by
    obtain ⟨e,hx,_,dom,eq,_⟩ := charts x.val (st (ks x.property))
    obtain ⟨V,ov,hv⟩ := e.embedding.isInducing.isOpen_iff.mp
      (s.openW.preimage (continuous_subtype_val (p := fun z => z ∈ e.domain)))
    have hV : e.coord ⟨x.val,hx⟩ ∈ V := by
      change (⟨x.val,hx⟩ : e.domain) ∈ e.coord ⁻¹' V
      rw [hv]
      exact ks x.property
    have hA := e.inside ⟨x.val,hx⟩
    rw [eq] at hV hA
    obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (((od.inter e.ambient.isOpen).inter ov).mem_nhds
        (show T x.val ∈ (D ∩ (e.ambient : Set _)) ∩ V from
          ⟨⟨kd (mem_image_of_mem _ x.property),hA⟩,hV⟩))
    have sub := closure_ball_subset_closedBall.trans hb
    refine ⟨ball (T x.val) δ,isOpen_ball,mem_ball_self hδ,?_,fun _ hy => (sub hy).1.1,
      ?_,e,fun _ hy => (sub hy).1.2,dom,eq⟩
    · refine ⟨T x.val,⟨fun _ => δ,fun _ => hδ⟩,?_⟩
      ext z
      rw [mem_ball,dist_eq_norm,pi_norm_lt_iff hδ]
      rfl
    · rintro y ⟨hy,hb'⟩
      have yd : y ∈ (e.domain : Set X) := by
        rw [dom]
        exact ⟨hy,(sub hb').1.2⟩
      have yy : (⟨y,yd⟩ : e.domain) ∈ e.coord ⁻¹' V := by
        rw [mem_preimage,eq]
        exact (sub hb').2
      rw [hv] at yy
      exact yy
  choose b ob mb good using localDisk
  obtain ⟨J,hJ⟩ := (hk.image (show Continuous T from
    continuous_pi fun j => Polyhedron.cont (t.F j))).elim_finite_subcover b ob (by
      rintro _ ⟨x,hx,rfl⟩
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mb ⟨x,hx⟩⟩)
  refine ⟨b '' (J : Set K),J.finite_toSet.image _,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hJ (mem_image_of_mem _ hx))
    exact mem_iUnion₂.mpr ⟨b j,mem_image_of_mem _ hj,h⟩
  · rintro _ ⟨j,_,rfl⟩
    exact good j

private lemma compactTrace (t : PolyhedralStage A) {Q : Set (Cn t.n)}
    (cq : IsCompact Q) (small : ∀ z ∈ Q, ∀ j, ‖z j‖ < 1) :
    IsCompact (t.W ∩ tupleValue A t.F ⁻¹' Q) := by
  obtain ⟨f,ef,_,proper,_⟩ := t.embedding
  let D := {z : Cn t.n | ∀ j, ‖z j‖ < 1}
  have h : IsCompact ((Subtype.val : D → Cn t.n) ⁻¹' Q) := by
    apply (IsInducing.subtypeVal.isCompact_preimage_iff ?_).mpr cq
    exact fun z hz => ⟨⟨z,small z hz⟩,rfl⟩
  have hi := (proper _ h).image (continuous_subtype_val (p := fun x => x ∈ t.W))
  convert hi using 1
  ext x
  constructor
  · rintro ⟨hx,hq⟩
    refine ⟨⟨x,hx⟩,?_,rfl⟩
    change (f _).val ∈ Q
    rwa [ef]
  · rintro ⟨y,hy,rfl⟩
    change (f y).val ∈ Q at hy
    rw [ef] at hy
    exact ⟨y.property,hy⟩

private lemma bound {K : Set X} (hk : IsCompact K) (g : X → ℝ)
    (cg : Continuous g) (sg : ∀ x ∈ K, g x < 1) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x ∈ K, g x < a := by
  rcases K.eq_empty_or_nonempty with h|h
  · subst K
    exact ⟨1/2,by norm_num,by norm_num,by simp⟩
  obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn h cg.continuousOn
  obtain ⟨a,ha,hb⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num) (sg x hx))
  exact ⟨a,((le_max_left _ _).trans_lt ha),hb,
    fun y hy => lt_of_le_of_lt (hm hy) ((le_max_right _ _).trans_lt ha)⟩

theorem lift_conditional : liftType.{u} := by
  intro X A s t st F _ K hk ks
  obtain ⟨inc,i,c,hc⟩ := st
  have sw : s.W ⊆ t.W := subset_closure.trans inc
  let T := tupleValue A t.F
  let S := tupleValue A s.F
  have ct : Continuous T := continuous_pi fun j => Polyhedron.cont (t.F j)
  have cs : Continuous S := continuous_pi fun j => Polyhedron.cont (s.F j)
  let R : Cn t.n → Cn s.n := fun z j => z (i j) / c j
  have cr : Continuous R := continuous_pi fun j => (continuous_apply (i j)).div_const _
  have eq (x : X) : R (T x) = S x := by
    funext j
    change globalValue A (t.F (i j)) x / c j = globalValue A (s.F j) x
    rw [(hc j).2]
    change globalValue A (Polyhedron.scale (s.F j) (c j)) x / c j = _
    rw [Polyhedron.scale_val,mul_div_cancel_left₀ _ (hc j).1]
  have small (p : PolyhedralStage A) (x : X) (hx : x ∈ p.W) :
      ‖tupleValue A p.F x‖ < 1 := by
    rw [p.cut] at hx
    exact (pi_norm_lt_iff one_pos).mpr hx.2
  obtain ⟨a,ha,ha1,hk'⟩ := bound hk (fun x => max ‖T x‖ ‖S x‖)
    (ct.norm.max cs.norm) (fun x hx => max_lt (small t x (sw (ks hx))) (small s x (ks hx)))
  obtain ⟨r,hr,closed,opened⟩ := cutRadii i c (fun j => (hc j).1) a ha
  let r₀ : Polyradius t.n := ⟨fun _ => a,fun _ => ha⟩
  let Q := closedPolydisc (0 : Cn t.n) r
  let D := polydisc (0 : Cn t.n) r
  have qeq : Q = {z | ‖z‖ ≤ a} ∩ {z | ‖R z‖ ≤ a} := by
    ext z
    exact (closed z).trans (and_congr (pi_norm_le_iff_of_nonneg ha.le).symm
      (pi_norm_le_iff_of_nonneg ha.le).symm)
  have deq : D = {z | ‖z‖ < a} ∩ {z | ‖R z‖ < a} := by
    ext z
    exact (opened z).trans (and_congr (pi_norm_lt_iff ha).symm (pi_norm_lt_iff ha).symm)
  have od : IsOpen D := by
    rw [deq]
    exact (isOpen_lt continuous_id.norm continuous_const).inter
      (isOpen_lt cr.norm continuous_const)
  have kd : T '' K ⊆ D := by
    rw [deq]
    rintro _ ⟨x,hx,rfl⟩
    change ‖T x‖ < a ∧ ‖R (T x)‖ < a
    rw [eq]
    exact max_lt_iff.mp (hk' x hx)
  let U : Opens (Cn t.n) := ⟨{z | ‖z‖ < 1} ∩ {z | ‖R z‖ < 1},
    (isOpen_lt continuous_id.norm continuous_const).inter (isOpen_lt cr.norm continuous_const)⟩
  let P : Opens X := ⟨t.W ∩ T ⁻¹' (U : Set _),t.openW.inter (U.isOpen.preimage ct)⟩
  have qu : Q ⊆ (U : Set _) := by
    rw [qeq]
    exact fun _ h => ⟨lt_of_le_of_lt h.1 ha1,lt_of_le_of_lt h.2 ha1⟩
  have us (z) (hz : z ∈ U) : ∀ j, ‖z j‖ < 1 := (pi_norm_lt_iff one_pos).mp hz.1
  have pc (x : X) (hx : x ∈ P) (h : x ∈ closure s.W) : x ∈ s.W := by
    have h1 : ‖R (T x)‖ < 1 := hx.2.2
    rw [eq] at h1
    rw [s.cut]
    exact ⟨s.inside h,(pi_norm_lt_iff one_pos).mp h1⟩
  let N : Opens X := ⟨(P : Set X) \ closure s.W,P.isOpen.sdiff isClosed_closure⟩
  have ne : (N : Set X) = (P : Set X) \ s.W := by
    ext x
    exact ⟨fun h => ⟨h.1,mt (@subset_closure _ _ s.W x) h.2⟩,
      fun h => ⟨h.1,fun e => h.2 (pc x h.1 e)⟩⟩
  have np : N ≤ P := fun _ h => h.1
  refine ⟨i,c,a,r₀,r,U,P,hc,ha,ha1,fun j => ⟨hr j,ha1⟩,?_,kd,
    refineCharts s t sw hk ks od kd,qu,us,rfl,?_,N,ne,np,glueZero F P (stageOpen s) N ne np⟩
  · ext z
    simpa only [mem_inter_iff,closedPolydisc,mem_ofPred_eq,Pi.zero_apply,sub_zero,r₀] using closed z
  · let L := t.W ∩ T ⁻¹' Q
    have cq : IsCompact Q := by
      rw [qeq]
      apply (isCompact_closedBall (0 : Cn t.n) a).of_isClosed_subset
      · exact (isClosed_le continuous_id.norm continuous_const).inter
          (isClosed_le cr.norm continuous_const)
      · intro z hz
        rw [mem_closedBall,dist_zero_right]
        exact hz.1
    refine ⟨compactTrace t cq (fun z hz => us z (qu hz)),?_,s.openW.preimage continuous_subtype_val⟩
    have E : {x : L | x.val ∈ s.W} = (Subtype.val : L → X) ⁻¹' closure s.W := by
      ext x
      exact ⟨fun h => subset_closure h,pc _ ⟨x.property.1,qu x.property.2⟩⟩
    rw [E]
    exact isClosed_closure.preimage continuous_subtype_val
end FourVolumes.AN05.PolyhedronLift

universe v8_closure_c2925c69535f92f8_u0
theorem _root_.«FourVolumes».«AN05».«PolyhedronLift».«lift» : _root_.«FourVolumes».«AN05».«PolyhedronLift».«liftType».{v8_closure_c2925c69535f92f8_u0} :=
  @_root_.«FourVolumes».«AN05».«PolyhedronLift».«lift_conditional».{v8_closure_c2925c69535f92f8_u0}
