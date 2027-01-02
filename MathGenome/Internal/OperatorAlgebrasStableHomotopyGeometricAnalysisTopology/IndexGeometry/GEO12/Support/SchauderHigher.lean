import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SchauderHigher
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderJetComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderJets

noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.Localization.Higher
open Sobolev Parabolic.Systems Flat
variable {M : Manifold} {K : Type} [RCLike K] {m k : ℕ}
variable {D U : Set (X M)} {I J : Set ℝ} {α B H : ℝ} {v : Fn M K}

theorem Jets.castReal {g : Fn M ℝ} (hg : Jets M D I k α B g)
    (ho : IsOpen D) (hi : UniqueDiffOn ℝ I) :
    Jets M D I k α B (fun p => (g p : K)) := by
  let L : ℝ →L[ℝ] K := RCLike.ofRealCLM
  induction k using Nat.strong_induction_on generalizing g with
  | h k ih =>
    rw [Jets]
    refine ⟨⟨hg.val.pos,fun p hp => ?_,fun p hp q hq => ?_⟩,fun h1 => ?_,fun h2 => ?_⟩
    · simpa using hg.val.norm p hp
    · rw [← RCLike.ofReal_sub]
      simpa only [RCLike.norm_ofReal,Real.norm_eq_abs] using hg.val.diff p hp q hq
    · obtain ⟨t,s,d⟩ := hg.space h1
      refine ⟨fun x hx a ha b hb => ?_,fun p hp =>
        (L.hasFDerivAt.comp _ (s p hp).hasFDerivAt).differentiableAt,fun e he => ?_⟩
      · rw [← RCLike.ofReal_sub]
        simpa only [RCLike.norm_ofReal,Real.norm_eq_abs] using t x hx a ha b hb
      apply (ih _ (by omega) (d e he)).restrict ho hi Subset.rfl Subset.rfl
      intro p hp
      exact congrArg (fun T : X M →L[ℝ] K => T e)
        (L.hasFDerivAt.comp _ (s p hp).hasFDerivAt).fderiv
    obtain ⟨t,d⟩ := hg.time h2
    refine ⟨fun p hp => (L.hasFDerivAt.comp_hasDerivWithinAt _ 
      (t p hp).hasDerivWithinAt).differentiableWithinAt,?_⟩
    apply (ih _ (by omega) d).restrict ho hi Subset.rfl Subset.rfl
    exact fun p hp => (L.hasFDerivAt.comp_hasDerivWithinAt _
      (t p hp).hasDerivWithinAt).derivWithin (hi _ hp.2)

theorem jetsSum {ι : Type} [Fintype ι] {g : ι → Fn M K}
    (ho : IsOpen D) (hi : UniqueDiffOn ℝ I) (hg : ∀ i, Jets M D I k α B (g i)) :
    Jets M D I k α (Fintype.card ι * B) (fun p => ∑ i, g i p) := by
  classical
  suffices ∀ s : Finset ι, Jets M D I k α (s.card * B) (fun p => ∑ i ∈ s, g i p) by
    exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,Finset.sum_empty]
    clear hg
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [Jets]
      refine ⟨⟨le_rfl,by simp,by simp⟩,fun h => ⟨by simp [TimeBound],fun _ _ =>
        differentiableAt_const _,fun e _ => ?_⟩,fun h =>
        ⟨fun _ _ => differentiableWithinAt_const _,?_⟩⟩
      · apply (ih (k-1) (by omega)).restrict ho hi Subset.rfl Subset.rfl
        intro p _
        simp [dx]
      · apply (ih (k-2) (by omega)).restrict ho hi Subset.rfl Subset.rfl
        intro p _
        simp [dt]
  | insert i s hn ih =>
    simp only [Finset.card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,Finset.sum_insert hn]
    rw [add_comm]
    exact (hg i).add ih ho hi

def op (A : Coeff M K m) (v : Unknown M K m) (u : Fin m) (p : X M × ℝ) : K :=
  (∑ i, ∑ j, A.A p i j • dx M (Pi.single i 1) (dx M (Pi.single j 1) (v u)) p) +
  (∑ i, ∑ w, A.B p i u w * dx M (Pi.single i 1) (v w) p) +
  (∑ w, A.C p u w * v w p)

structure Good (M : Manifold) (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α H : ℝ)
    (A : Coeff M K m) : Prop where
  a : ∀ i j, Jets M D I k α H (fun p => A.A p i j)
  b : ∀ i u w, Jets M D I k α H (fun p => A.B p i u w)
  c : ∀ u w, Jets M D I k α H (fun p => A.C p u w)

def factor (M : Manifold) (m k : ℕ) (H : ℝ) :=
  ((M.dim:ℝ)*M.dim + M.dim*(m:ℝ) + m) * (2^(k+1)*H)

theorem unit_le (i : Ix M) : ‖(Pi.single i 1 : X M)‖ ≤ 1 := by
  simp [Pi.norm_single]

theorem op_bound {A : Coeff M K m} {w : Unknown M K m}
    (ho : IsOpen D) (hi : UniqueDiffOn ℝ I) (hA : Good M D I k α H A)
    (hw : ∀ i, Jets M D I k α B (w i))
    (hg : ∀ i, ∀ e, ‖e‖ ≤ 1 → Jets M D I (k+1) α B (dx M e (w i))) (u : Fin m) :
    Jets M D I k α (factor M m k H * B) (op A w u) := by
  have h1 (i : Ix M) (j) := hg j _ (unit_le (M := M) i)
  have h2 (i j : Ix M) := ((h1 j u).space (by omega)).2.2 _ (unit_le (M := M) i)
  have ha := jetsSum ho hi fun i => jetsSum ho hi fun j =>
    ((hA.a i j).castReal (K := K) ho hi).mul (h2 i j) ho hi
  have hb := jetsSum ho hi fun i => jetsSum ho hi fun j =>
    (hA.b i u j).mul ((h1 i j).lower (by omega : k ≤ _) le_rfl) ho hi
  have hc := jetsSum ho hi fun j =>
    (hA.c u j).mul ((hw j).lower (by omega : k ≤ _) le_rfl) ho hi
  have h := (ha.add hb ho hi).add hc ho hi
  simp only [Ix,Fintype.card_fin,← RCLike.real_smul_eq_coe_mul] at h
  apply h.lower le_rfl
  unfold factor
  exact le_of_eq (by ring)

variable {A : Coeff M K m} {w f : Unknown M K m} {e : X M} {h : ℝ}

def deltaCoeff (A : Coeff M K m) (h : ℝ) (e : X M) : Coeff M K m where
  A p i j := diffQ M h e (fun q => A.A q i j) p
  B p i u j := diffQ M h e (fun q => A.B q i u j) p
  C p u j := diffQ M h e (fun q => A.C q u j) p

def source (A : Coeff M K m) (w f : Unknown M K m) (h : ℝ) (e : X M) :
    Unknown M K m := fun u p =>
  op (deltaCoeff A h e) (fun i => translate M (h • e) (w i)) u p + diffQ M h e (f u) p

theorem op_delta (ho : IsOpen U) (hs : U ⊆ D) (ht : ∀ x ∈ U, x + h • e ∈ D)
    (hw : ∀ i, Jets M D I (k+2) α B (w i)) (u : Fin m)
    (p : X M × ℝ) (hp : p ∈ U ×ˢ I) :
    diffQ M h e (op A w u) p =
      op A (fun i => diffQ M h e (w i)) u p +
      op (deltaCoeff A h e) (fun i => translate M (h • e) (w i)) u p := by
  have hd (i) (z : X M) (q : X M × ℝ) (hq : q ∈ U ×ˢ I) :
      dx M z (diffQ M h e (w i)) q = diffQ M h e (dx M z (w i)) q :=
    dx_delta ((hw i).space (by omega)).2.1 ⟨hs hq.1,hq.2⟩ ⟨ht _ hq.1,hq.2⟩ z
  have hdd (i j : Ix M) :
      dx M (Pi.single i 1) (dx M (Pi.single j 1) (diffQ M h e (w u))) p =
      diffQ M h e (dx M (Pi.single i 1) (dx M (Pi.single j 1) (w u))) p := by
    have heq : (fun y => dx M (Pi.single j 1) (diffQ M h e (w u)) (y,p.2)) =ᶠ[𝓝 p.1]
        fun y => diffQ M h e (dx M (Pi.single j 1) (w u)) (y,p.2) :=
      (eventually_mem_set.mpr (ho.mem_nhds hp.1)).mono fun y hy => hd _ _ _ ⟨hy,hp.2⟩
    refine (congrArg (fun L : X M →L[ℝ] K => L (Pi.single i 1)) heq.fderiv_eq).trans ?_
    exact dx_delta ((((hw u).space (by omega)).2.2 _ (unit_le (M := M) j)).space
      (by omega)).2.1 ⟨hs hp.1,hp.2⟩ ⟨ht _ hp.1,hp.2⟩ _
  have hm (a b : K) (s t : K) :
      h⁻¹ • (a*s - b*t) = b * (h⁻¹ • (s-t)) + (h⁻¹ • (a-b))*s := by
    simp only [RCLike.real_smul_eq_coe_mul]
    ring
  have hr (a b : ℝ) (s t : K) :
      h⁻¹ • (a • s - b • t) = b • (h⁻¹ • (s-t)) + (h⁻¹ • (a-b)) • s := by
    rw [smul_eq_mul,mul_smul,sub_smul,smul_comm b]
    simp only [smul_sub]
    abel
  unfold op
  simp only [hdd,fun i z => hd i z p hp,dx_translate]
  simp only [deltaCoeff,diffQ,translate,Function.comp_apply,add_sub_add_comm,
    ← Finset.sum_sub_distrib,smul_add,Finset.smul_sum,hr,hm,Finset.sum_add_distrib]
  abel

theorem solved_delta (ho : IsOpen U) (hi : UniqueDiffOn ℝ I)
    (hs : U ⊆ D) (ht : ∀ x ∈ U, x + h • e ∈ D)
    (hw : ∀ i, Jets M D I (k+2) α B (w i)) (eq : solves (M := M) D I A w f) :
    solves (M := M) U I A (fun i => diffQ M h e (w i)) (source A w f h e) := by
  intro x hx t ht' u
  let p := (x,t)
  change dt M I (diffQ M h e (w u)) p =
    op A (fun i => diffQ M h e (w i)) u p + source A w f h e u p
  rw [dt_delta (h := h) (e := e) (p := p) ((hw u).time (by omega)).1 hi ⟨hs hx,ht'⟩ ⟨ht x hx,ht'⟩]
  unfold source
  rw [← add_assoc,← op_delta ho hs ht hw u p ⟨hx,ht'⟩]
  have he (q : X M × ℝ) (hq : q ∈ D ×ˢ I) :
      dt M I (w u) q = op A w u q + f u q := eq _ hq.1 _ hq.2 u
  unfold diffQ
  rw [he (move M (h • e) p) ⟨ht x hx,ht'⟩,he p ⟨hs hx,ht'⟩,add_sub_add_comm,smul_add]

theorem Good.sub {j : ℕ} (hg : Good M D I k α H A) (ho : IsOpen U)
    (hi : UniqueDiffOn ℝ J) (hs : U ⊆ D) (ht : J ⊆ I) (hj : j ≤ k) :
    Good M U J j α H A :=
  ⟨fun i l => ((hg.a i l).lower hj le_rfl).restrict ho hi hs ht (fun _ _ => rfl),
   fun i u l => ((hg.b i u l).lower hj le_rfl).restrict ho hi hs ht (fun _ _ => rfl),
   fun u l => ((hg.c u l).lower hj le_rfl).restrict ho hi hs ht (fun _ _ => rfl)⟩

theorem solved_sub (eq : solves (M := M) D I A w f)
    (hw : ∀ i, Jets M D I (k+2) α B (w i))
    (hi : UniqueDiffOn ℝ J) (hs : U ⊆ D) (ht : J ⊆ I) :
    solves (M := M) U J A w f := by
  intro x hx t hy i
  have hd := ((hw i).time (by omega)).1 (x,t) ⟨hs hx,ht hy⟩
  exact ((hd.hasDerivWithinAt.mono ht).derivWithin (hi t hy)).trans (eq x (hs hx) t (ht hy) i)

theorem recover {P Q : ℝ} (ho : IsOpen D) (hi : UniqueDiffOn ℝ I)
    (hw : ∀ i, Jets M D I (k+2) α P (w i))
    (hg : ∀ i, ∀ e, ‖e‖ ≤ 1 → Jets M D I (k+2) α Q (dx M e (w i)))
    (ha : Good M D I (k+1) α H A) (hf : ∀ i, Jets M D I (k+1) α B (f i))
    (eq : solves (M := M) D I A w f) (hp : P ≤ Q) (hn : 0 ≤ H) (hb : 0 ≤ B) (u : Fin m) :
    Jets M D I (k+1+2) α ((factor M m (k+1) H + 1)*Q + B) (w u) := by
  have hq := (hg u 0 (by simp)).val.pos
  have hfac : 0 ≤ factor M m (k+1) H := by unfold factor; positivity
  have hle : Q ≤ (factor M m (k+1) H + 1)*Q + B := by nlinarith
  have hv := (hw u).lower le_rfl (hp.trans hle)
  rw [Jets]
  refine ⟨hv.val,fun _ => ⟨(hv.space (by omega)).1,(hv.space (by omega)).2.1,
    fun e he => (hg u e he).lower le_rfl hle⟩,fun _ => ⟨(hv.time (by omega)).1,?_⟩⟩
  have ht := (op_bound ho hi ha (fun i => (hw i).lower (by omega) hp) hg u).add (hf u) ho hi
  apply (ht.lower le_rfl (by nlinarith :
    factor M m (k+1) H * Q + B ≤ (factor M m (k+1) H + 1)*Q + B)).restrict
    ho hi Subset.rfl Subset.rfl
  exact fun p hp => eq _ hp.1 _ hp.2 u

def Step (M : Manifold) (K : Type) [RCLike K] (m k : ℕ) (α l L H T : ℝ) (C : ℝ) (n : ℕ) :=
  ∀ (x : X M) (r R a b c δ : ℝ), 0 < r → δ ∈ Ioc 0 1 → r + δ ≤ R →
  a ≤ c → c < b → b - a ≤ T → (c = a ∨ a + δ^2 ≤ c) →
  let D := Metric.ball x R
  let U := Metric.ball x r
  let I := Icc a b
  let J := Icc c b
  ∀ A : Coeff M K m, (∀ p ∈ D ×ˢ I, elliptic (M := M) l L (A.A p)) →
  Good M D I k α H A →
  ∀ w f : Unknown M K m, solves (M := M) D I A w f →
  ∀ B : ℝ, 0 ≤ B →
  (∀ i, Jets M D I k α B (f i)) →
  (∀ i, (∃ P, Jets M D I 2 α P (w i)) ∧
    supCost (M := M) (D ×ˢ I) (w i) ≤ ENNReal.ofReal B) →
  (c = a → ∀ i, Jets M D I (k+2) α B (fun p => w i (p.1,a))) →
  ∀ i, Jets M U J (k+2) α (C * (δ⁻¹)^n * B) (w i)

def Estimate (M : Manifold) (K : Type) [RCLike K] (m k : ℕ) (α l L H T : ℝ) :=
  ∃ C : ℝ, ∃ n : ℕ, 1 ≤ C ∧
 Step M K m k α l L H T C n

variable {l L T : ℝ}

theorem estimate_zero (base : baseEstimate) (ha : 0 < α) (ha' : α < 1)
    (hl : 0 < l) (hl' : l ≤ L) (hn : 0 ≤ H) (ht : 0 < T) :
    Estimate M K m 0 α l L H T := by
  obtain ⟨R₀,hR,cr⟩ := jets_to_controlled M ℝ 0 α T ha ha' ht
  obtain ⟨P,hP,cp⟩ := jets_to_controlled M K 0 α T ha ha' ht
  obtain ⟨Q,hQ,cq⟩ := jets_to_controlled M K 2 α T ha ha' ht
  obtain ⟨W,hW,cw⟩ := controlled_to_jets M K 2 α T ha ha' ht
  obtain ⟨C,n,hC,hb⟩ := base M K m α l L ((R₀+P)*H) T ha ha' hl hl'
    (by positivity) ht
  refine ⟨1 + W*C*(P+1+Q),n,by exact le_add_of_nonneg_right (by positivity),?_⟩
  intro x r R a b c δ hr hd hR' hac hcb hT hg D U I J A he hA w f eq B hB hf hw hz i
  have hab := hac.trans_lt hcb
  have hδ := hd.1
  have ba : bounds D I 0 α l L ((R₀+P)*H) A := by
    refine ⟨he,fun j z => ?_,fun j u z => ?_,fun u z => ?_⟩
    · obtain ⟨reg,cost⟩ := cr x R a b H hab hT hn _ (hA.a j z)
      exact ⟨reg,cost.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
    · obtain ⟨reg,cost⟩ := cp x R a b H hab hT hn _ (hA.b j u z)
      exact ⟨reg,cost.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
    · obtain ⟨reg,cost⟩ := cp x R a b H hab hT hn _ (hA.c u z)
      exact ⟨reg,cost.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
  have hv := hb x r R a b c δ hr hd hR' hac hcb hT hg A ba w f eq (P*B) B (Q*B)
    (by positivity) hB (by positivity) (fun j => cp x R a b B hab hT hB _ (hf j))
    (fun j => by
      obtain ⟨V,hv⟩ := (hw j).1
      obtain ⟨reg,cost⟩ := cq x R a b V hab hT hv.val.pos _ hv
      exact ⟨reg,cost.trans_lt ENNReal.ofReal_lt_top,(hw j).2⟩)
    (fun h j => cq x R a b B hab hT hB _ (hz h j)) i
  have he' : 0 ≤ (if c = a then Q*B else 0) := by split <;> positivity
  apply (cw x r c b _ hcb (by linarith) (by positivity) _ hv).lower le_rfl
  calc
    _ ≤ W * (C * (δ⁻¹)^n * (P*B+B+Q*B)) := by
      gcongr
      split <;> first | exact le_rfl | positivity
    _ = W*C*(P+1+Q) * (δ⁻¹)^n * B := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

theorem Jets.finiteQ (hv : Jets M D I 2 α B v) (ho : IsOpen U)
    (hi : UniqueDiffOn ℝ I) (hs : U ⊆ D) (ht : ∀ x ∈ U, x+h • e ∈ D) :
    ∃ P, Jets M U I 2 α P (Higher.diffQ M h e v) := by
  have hu := hv.restrict (w := v) ho hi hs Subset.rfl (fun _ _ => rfl)
  have hw := ((hv.translate ht).add (hu.smul (-1) ho hi) ho hi).smul h⁻¹ ho hi
  refine ⟨_,hw.restrict ho hi Subset.rfl Subset.rfl ?_⟩
  intro p _
  simp [Higher.diffQ, Higher.translate,sub_eq_add_neg]

theorem source_bound {x : X M} {R a b P : ℝ}
    (hab : a < b) (ho : IsOpen U) (hs : U ⊆ Metric.ball x R)
    (ht : ∀ y ∈ U, y+h • e ∈ Metric.ball x R) (hh : 0 < h) (he : ‖e‖ ≤ 1)
    (hA : Good M (Metric.ball x R) (Icc a b) (k+1) α H A)
    (hw : ∀ i, Jets M (Metric.ball x R) (Icc a b) (k+2) α P (w i))
    (hf : ∀ i, Jets M (Metric.ball x R) (Icc a b) (k+1) α B (f i)) (u : Fin m) :
    Jets M U (Icc a b) k α (factor M m k H * P + B) (source A w f h e u) := by
  have hi := uniqueDiffOn_Icc hab
  have hc : Good M U (Icc a b) k α H (deltaCoeff A h e) :=
    ⟨fun i j => (hA.a i j).diffQ_ball hab hh he ho hs ht,
     fun i j z => (hA.b i j z).diffQ_ball hab hh he ho hs ht,
     fun i j => (hA.c i j).diffQ_ball hab hh he ho hs ht⟩
  have hv (i) := (hw i).translate ht
  exact (op_bound ho hi hc (fun i => (hv i).lower (by omega) le_rfl)
    (fun i => ((hv i).space (by omega)).2.2) u).add
      ((hf u).diffQ_ball hab hh he ho hs ht) ho hi

theorem gradient {C a b c r δ : ℝ} {n : ℕ} {x : X M}
    (ih : Step M K m k α l L H T C n) (ha : 0 < α)
    (hr : 0 < r) (hd : δ ∈ Ioc 0 1) (hac : a ≤ c) (hcb : c < b)
    (hT : b-a ≤ T) (hg : c = a ∨ a + δ^2 ≤ c)
    (he : ∀ p ∈ Metric.ball x (r+2*δ) ×ˢ Icc a b, elliptic (M := M) l L (A.A p))
    (hA : Good M (Metric.ball x (r+2*δ)) (Icc a b) (k+1) α H A)
    (eq : solves (M := M) (Metric.ball x (r+2*δ)) (Icc a b) A w f)
    (hn : 0 ≤ H) (hb : 0 ≤ B)
    (hw : ∀ i, Jets M (Metric.ball x (r+2*δ)) (Icc a b) (k+2) α B (w i))
    (hf : ∀ i, Jets M (Metric.ball x (r+2*δ)) (Icc a b) (k+1) α B (f i))
    (hz : c = a → ∀ i, Jets M (Metric.ball x (r+2*δ)) (Icc a b) (k+1+2) α B
      (fun p => w i (p.1,a))) (u : Fin m) (z : X M) (hZ : ‖z‖ ≤ 1) :
    Jets M (Metric.ball x r) (Icc c b) (k+2) α
      (C * (δ⁻¹)^n * ((factor M m k H + 1)*B)) (dx M z (w u)) := by
  have hab := hac.trans_lt hcb
  have hi := uniqueDiffOn_Icc hab
  have hd' := hd.1
  have hs : Metric.ball x (r+δ) ⊆ Metric.ball x (r+2*δ) :=
    Metric.ball_subset_ball (by linarith)
  have hp : 0 ≤ factor M m k H := by unfold factor; positivity
  have hle : B ≤ (factor M m k H + 1)*B := by nlinarith
  apply Jets.limit_ball (L := 𝓝[>] (0:ℝ)) (u := fun h => diffQ M h z (w u)) hcb ha
  · filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds hd').filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with h hh hh'
    change 0 < h at hh
    change h < δ at hh'
    have ht (y) (hy : y ∈ Metric.ball x (r+δ)) : y+h • z ∈ Metric.ball x (r+2*δ) := by
      rw [Metric.mem_ball] at hy ⊢
      apply lt_of_le_of_lt (dist_triangle _ y _)
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
      nlinarith
    have hq := solved_delta Metric.isOpen_ball hi hs ht hw eq
    apply ih x r (r+δ) a b c δ hr hd le_rfl hac hcb hT hg A
      (fun p h => he p ⟨hs h.1,h.2⟩) (hA.sub Metric.isOpen_ball hi hs Subset.rfl (by omega))
      _ _ hq _ (hb.trans hle) _ _ _ u
    · intro i
      exact (source_bound hab Metric.isOpen_ball hs ht hh hZ hA hw hf i).lower le_rfl
        (by rw [add_mul,one_mul])
    · intro i
      have hlow := (hw i).lower (show 1 ≤ k+2 by omega) le_rfl
      have hsup := hlow.diffQ_ball hab hh hZ Metric.isOpen_ball hs ht
      exact ⟨((hw i).lower (show 2 ≤ k+2 by omega) le_rfl).finiteQ Metric.isOpen_ball hi hs ht,
        iSup_le fun p => iSup_le fun h => ENNReal.ofReal_le_ofReal
          ((hsup.val.norm p h).trans hle)⟩
    · intro hca i
      exact ((hz hca i).diffQ_ball hab hh hZ Metric.isOpen_ball hs ht).lower le_rfl hle
  · intro p hp'
    have hx : p ∈ Metric.ball x (r+2*δ) ×ˢ Icc a b :=
      ⟨Metric.ball_subset_ball (by linarith : r ≤ r+2*δ) hp'.1,hac.trans hp'.2.1,hp'.2.2⟩
    exact ((((hw u).space (by omega)).2.1 p hx).hasFDerivAt.hasLineDerivAt
      z).tendsto_slope_zero_right

theorem smaller {a c r R δ : ℝ}
    (hr : 0 < r) (hd : δ ∈ Ioc 0 1) (hR : r + δ ≤ R) (hac : a ≤ c)
    (hg : c = a ∨ a + δ^2 ≤ c) :
    ∃ d : ℝ, a ≤ d ∧ d ≤ c ∧ (d = a ∨ a+(δ/4)^2 ≤ d) ∧
      (c = d ∨ d+(δ/4)^2 ≤ c) ∧ (d = a → c = a) ∧ (c = d → c = a) ∧
      0 < r+2*(δ/4) ∧ r+2*(δ/4)+δ/4 ≤ R := by
  have h := hd.1
  rcases hg with hca|hca
  · subst c
    exact ⟨a,le_rfl,le_rfl,.inl rfl,.inl rfl,fun _ => rfl,fun _ => rfl,by linarith,by linarith⟩
  · refine ⟨a+(δ/4)^2,by nlinarith,by nlinarith,.inr le_rfl,.inr (by nlinarith),
      fun _ => by nlinarith,fun _ => by nlinarith,by linarith,by linarith⟩

theorem estimate_succ (ih' : Estimate M K m k α l L H T)
    (ha : 0 < α) (hn : 0 ≤ H) : Estimate M K m (k+1) α l L H T := by
  obtain ⟨C,n,hC,ih⟩ := ih'
  let F := factor M m k H
  let G := factor M m (k+1) H
  have hF : 0 ≤ F := by unfold F factor; positivity
  have hG : 0 ≤ G := by unfold G factor; positivity
  have hconst : 1 ≤ (G+2)*(F+1)*(C*4^n)^2 := by
    have h4 : (1:ℝ) ≤ 4^n := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hC h4))
  refine ⟨(G+2)*(F+1)*(C*4^n)^2,n+n,hconst,?_⟩
  intro x r R a b c δ hr hd hR hac hcb hT hg D U I J A he hA w f eq B hb hf hw hz u
  obtain ⟨d,had,hdc,g₁,g₂,ed,ec,hr',hR'⟩ := smaller hr hd hR hac hg
  have hdb := hdc.trans_lt hcb
  have hd' : δ/4 ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hd.1],by linarith [hd.2]⟩
  let P := C * ((δ/4)⁻¹)^n
  have hp : 1 ≤ P := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (one_le_inv₀ hd'.1 |>.mpr hd'.2))
  have hb' : B ≤ P*B := le_mul_of_one_le_left hb hp
  have hp' := hb.trans hb'
  let W := Metric.ball x (r+2*(δ/4))
  let Y := Icc d b
  have hi := uniqueDiffOn_Icc (had.trans_lt hdb)
  have hy := uniqueDiffOn_Icc hdb
  have hj := uniqueDiffOn_Icc hcb
  have hs : W ⊆ D := Metric.ball_subset_ball (by linarith [hd'.1])
  have hu : U ⊆ W := Metric.ball_subset_ball (by linarith [hd'.1])
  have ht : Y ⊆ I := Icc_subset_Icc had le_rfl
  have hjy : J ⊆ Y := Icc_subset_Icc hdc le_rfl
  have hv : ∀ i, Jets M W Y (k+2) α (P*B) (w i) :=
    ih x _ R a b d _ hr' hd' hR' had hdb hT g₁ A he
      (hA.sub Metric.isOpen_ball hi Subset.rfl Subset.rfl (by omega)) w f eq B hb
      (fun i => (hf i).lower (by omega) le_rfl) hw
      (fun h i => (hz (ed h) i).lower (by omega) le_rfl)
  have eq' : solves (M := M) W Y A w f := by
    intro y hy' t ht' i
    obtain ⟨V,hv'⟩ := (hw i).1
    have h := (hv'.time le_rfl).1 (y,t) ⟨hs hy',ht ht'⟩
    exact ((h.hasDerivWithinAt.mono ht).derivWithin (hy _ ht')).trans
      (eq y (hs hy') t (ht ht') i)
  have a' := hA.sub Metric.isOpen_ball hy hs ht le_rfl
  have f' (i) := ((hf i).lower le_rfl hb').restrict (w := f i)
    Metric.isOpen_ball hy hs ht (fun _ _ => rfl)
  have z' (h : c = d) (i) : Jets M W Y (k+1+2) α (P*B) (fun p => w i (p.1,d)) := by
    have hda := h.symm.trans (ec h)
    apply ((hz (ec h) i).lower le_rfl hb').restrict Metric.isOpen_ball hy hs ht
    intro p _
    rw [hda]
  have grad := gradient ih ha hr hd' hdc hcb (by linarith) g₂
    (fun p h => he p ⟨hs h.1,ht h.2⟩) a' eq' hn hp' hv f' z'
  let Q := P * ((F+1)*(P*B))
  have hq : P*B ≤ Q := (le_mul_of_one_le_left hp' (show 1 ≤ F+1 by linarith)).trans
    (le_mul_of_one_le_left (by positivity) hp)
  have result := recover Metric.isOpen_ball hj
    (fun i => (hv i).restrict (w := w i) Metric.isOpen_ball hj hu hjy (fun _ _ => rfl))
    grad (a'.sub Metric.isOpen_ball hj hu hjy le_rfl)
    (fun i => (f' i).restrict (w := f i) Metric.isOpen_ball hj hu hjy (fun _ _ => rfl))
    (solved_sub eq' hv hj hu hjy) hq hn hp' u
  apply result.lower le_rfl
  change (G+1)*Q + P*B ≤ _
  calc
    _ ≤ (G+1)*Q + Q := by gcongr
    _ = _ := by
      unfold Q P
      rw [inv_div,div_eq_mul_inv,mul_pow,pow_add]
      ring


theorem estimate_all (base : baseEstimate) (ha : 0 < α) (ha' : α < 1)
    (hl : 0 < l) (hl' : l ≤ L) (hn : 0 ≤ H) (ht : 0 < T) :
    Estimate M K m k α l L H T := by
  induction k with
  | zero => exact estimate_zero base ha ha' hl hl' hn ht
  | succ k ih => exact estimate_succ ih ha hn

end IndexGeometry.GEO12.Localization.Higher

namespace IndexGeometry.GEO12.Localization
open Higher Sobolev Parabolic.Systems Flat

theorem higher_of_base : baseEstimate → cylinderEstimate := by
  intro base M K _ m k α l L H T ha ha' hl hl' hn ht
  obtain ⟨E,hE,ce⟩ := controlled_to_jets M ℝ k α T ha ha' ht
  obtain ⟨P,hP,cp⟩ := controlled_to_jets M K k α T ha ha' ht
  obtain ⟨Q,hQ,cq⟩ := controlled_to_jets M K (k+2) α T ha ha' ht
  obtain ⟨V,hV,cv⟩ := controlled_to_jets M K 2 α T ha ha' ht
  obtain ⟨W,hW,cw⟩ := jets_to_controlled M K (k+2) α T ha ha' ht
  obtain ⟨C,n,hC,ih⟩ := estimate_all (M := M) (K := K) (m := m) (k := k)
    base ha ha' hl hl' (show 0 ≤ (E+P)*H by positivity) ht
  have hC' : 0 < C := by linarith
  refine ⟨W*C*(P+Q+1),n,by positivity,?_⟩
  intro x r R a b c δ hr hd hR hac hcb hT hg D U I J A hA w f eq F S Z hF hS hZ hf hw hz u
  have hab := hac.trans_lt hcb
  have hδ := hd.1
  have good : Good M D I k α ((E+P)*H) A :=
    ⟨fun i j => (ce x R a b H hab hT hn _ (hA.2.1 i j)).lower le_rfl (by nlinarith),
     fun i j z => (cp x R a b H hab hT hn _ (hA.2.2.1 i j z)).lower le_rfl (by nlinarith),
     fun i j => (cp x R a b H hab hT hn _ (hA.2.2.2 i j)).lower le_rfl (by nlinarith)⟩
  let Y := F + S + if c = a then Z else 0
  have hy : F + S ≤ Y := le_add_of_nonneg_right (by split <;> positivity)
  have hyf := (le_add_of_nonneg_right hS : F ≤ F + S).trans hy
  have hys := (le_add_of_nonneg_left hF : S ≤ F + S).trans hy
  have hy' := hF.trans hyf
  let B := (P+Q+1)*Y
  have hs : S ≤ B := hys.trans (le_mul_of_one_le_left hy' (by linarith))
  have hpf : P*F ≤ B := mul_le_mul (by linarith) hyf hF (by positivity)
  have hb := hS.trans hs
  have out := ih x r R a b c δ hr hd hR hac hcb hT hg A hA.1 good w f eq B hb
    (fun i => (cp x R a b F hab hT hF _ (hf i)).lower le_rfl hpf)
    (fun i => by
      obtain ⟨reg,fin,cost⟩ := hw i
      refine ⟨?_,cost.trans (ENNReal.ofReal_le_ofReal hs)⟩
      let N := localNorm (M := M) D I 2 α (w i)
      exact ⟨_,cv x R a b N.toReal hab hT ENNReal.toReal_nonneg _ ⟨reg,
        (ENNReal.ofReal_toReal fin.ne).symm.le⟩⟩)
    (fun h i => by
      have hz' : Z ≤ Y := by unfold Y; rw [if_pos h]; linarith
      exact (cq x R a b Z hab hT hZ _ (hz h i)).lower le_rfl
        (mul_le_mul (by linarith) hz' hZ (by positivity))) u
  have res := cw x r c b _ hcb (by linarith) out.val.pos _ out
  have hcost : W * (C * (δ⁻¹)^n * B) = W*C*(P+Q+1) * (δ⁻¹)^n * Y := by
    unfold B
    ring
  rw [hcost] at res
  exact res

end IndexGeometry.GEO12.Localization

