import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpMatch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TriangleCompletion

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpSupport
namespace LocalUniformity.SpMatch

open SpRecordsSpec SpRelationSpec SpFailuresSpec SpSupportSpec SpExpandSpec SpReachSpec SpMatchSpec
open scoped BigOperators Classical

noncomputable section

private theorem card_le_image_mul {A B : Type*} [DecidableEq B] (P : Finset A) (f : A → B)
    (b : ℝ) (h : ∀ y ∈ P.image f, ((P.filter fun a => f a = y).card : ℝ) ≤ b) :
    (P.card : ℝ) ≤ b * (P.image f).card := by
  rw [Finset.card_eq_sum_card_image f P, Nat.cast_sum]
  simpa [nsmul_eq_mul, mul_comm] using (Finset.sum_le_sum h)

private theorem largeDegree {A : Type*} (P : Finset A) (rel : A → A → Prop) (a₀ : A)
    (ha : a₀ ∈ P)
    (haBad : ((P.filter fun b => ¬ rel a₀ b).card : ℝ) ≤ P.card / 4)
    (hall : (((P ×ˢ P).filter fun p => ¬ rel p.1 p.2).card : ℝ) ≤
      (P.card : ℝ) ^ 2 / 8) :
    ∃ Q ⊆ P, a₀ ∈ Q ∧ (P.card : ℝ) ≤ 2 * Q.card ∧
      ∀ a ∈ Q, ∀ b ∈ Q,
        (P.card : ℝ) ≤ 2 * (P.filter fun c => rel a c ∧ rel b c).card := by
  let bad := fun a => P.filter fun b => ¬ rel a b
  let Q := P.filter fun a => ((bad a).card : ℝ) ≤ P.card / 4
  let W := P.filter fun a => (P.card : ℝ) / 4 < (bad a).card
  have hW : (W.card : ℝ) * (P.card / 4) ≤ ∑ a ∈ W, ((bad a).card : ℝ) := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s := W)
      (fun a ha => (Finset.mem_filter.mp ha).2.le))
  have hsum : (∑ a ∈ P, ((bad a).card : ℝ)) ≤ (P.card : ℝ) ^ 2 / 8 := by
    let f : A × A → A := Prod.fst
    let S := (P ×ˢ P).filter fun p => ¬ rel p.1 p.2
    have hmaps : ∀ p ∈ S, f p ∈ P := fun p hp =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hfib (a : A) (ha' : a ∈ P) :
        (S.filter fun p => f p = a).card = (bad a).card := by
      have heq : (S.filter fun p => f p = a) = (bad a).image (fun b => (a,b)) := by
        ext ⟨x,y⟩
        simp [S, f, bad, Prod.ext_iff]
        aesop
      rw [heq, Finset.card_image_of_injective]
      intro b c h
      exact congrArg Prod.snd h
    have hc := Finset.card_eq_sum_card_fiberwise hmaps
    calc
      _ = (S.card : ℝ) := by
        conv_rhs => rw [hc, Nat.cast_sum]
        exact Finset.sum_congr rfl (fun a ha' => by rw [hfib a ha'])
      _ ≤ _ := hall
  have hWs : (∑ a ∈ W, ((bad a).card : ℝ)) ≤ ∑ a ∈ P, ((bad a).card : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)
  have hpos : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨a₀, ha⟩
  have hhalf : (W.card : ℝ) ≤ P.card / 2 := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < (P.card : ℝ) / 4 by positivity)).mp
    nlinarith [hW.trans (hWs.trans hsum)]
  have hpq : W.card + Q.card = P.card := by
    dsimp [W,Q]
    simpa only [not_lt] using Finset.card_filter_add_card_filter_not (s := P)
      (fun a => ((P.card : ℝ) / 4 < (bad a).card))
  refine ⟨Q, Finset.filter_subset _ _, Finset.mem_filter.mpr ⟨ha, haBad⟩, ?_, ?_⟩
  · have hh : (W.card : ℝ) + Q.card = P.card := by exact_mod_cast hpq
    linarith
  · intro a ha' b hb'
    have hal := (Finset.mem_filter.mp ha').2
    have hbl := (Finset.mem_filter.mp hb').2
    have hp : (bad a ∪ bad b) ∪ (P.filter fun c => rel a c ∧ rel b c) = P := by
      ext x
      simp [bad]
      tauto
    have hc := Finset.card_union_le (bad a ∪ bad b) (P.filter fun c => rel a c ∧ rel b c)
    rw [hp] at hc
    have h1 : (P.card : ℝ) ≤ ((bad a ∪ bad b).card : ℝ) +
        (P.filter fun c => rel a c ∧ rel b c).card := by exact_mod_cast hc
    have h2 : ((bad a ∪ bad b).card : ℝ) ≤ (bad a).card + (bad b).card := by
      exact_mod_cast Finset.card_union_le (bad a) (bad b)
    linarith

universe u v w z

set_option maxHeartbeats 1200000 in
theorem matchEdge_conditional : matchEdgeStatement.{u,v,w,z} := by
  intro k d
  obtain ⟨r, s, _, htri⟩ := TriangleCompletion.complete.{u,v,w} k d
  refine ⟨r, s, ?_⟩
  intro N X V E _ _ C G U H ζ D Dc K Dn α B ell e covers F hmodel hdiam hK hnext hlen
    hcover hF ha he hsupport hfail hlarge
  let I := G.incidence
  let a₀ : V × ℕ := (I.src e, ell)
  obtain ⟨F', hF', ha', hFF'⟩ := hcover.2.2 F hF a₀ ha
  have hcluster := (hcover.1 F' hF').2
  have hsub := (hcover.1 F' hF').1
  let S := supported G U (I.p e) (I.q e) F'
  have hs : α * (F'.card : ℝ) ≤ (S.card : ℝ) := by
    by_contra! h
    exact hsupport (Finset.mem_filter.mpr ⟨he, 0, Finset.mem_singleton_self _, F', hF', ha', h⟩)
  have haS : a₀ ∈ S := Finset.mem_filter.mpr ⟨ha', e, he, rfl, rfl, rfl⟩
  obtain ⟨hm0, hm1, hm2, hm3⟩ := hlarge
  let m := ⌈α * (F.card : ℝ)⌉₊
  have hmp : 0 < m := by exact_mod_cast hm0
  have hpos := Nat.ceil_pos.mp hmp
  have hα : 0 ≤ α := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg F.card)
    linarith
  have hmS : m ≤ S.card := Nat.ceil_le.mpr
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hFF') hα).trans hs)
  have hex : ∃ P ⊆ S, a₀ ∈ P ∧ P.card = m := by
    have haux : m - 1 ≤ (S.erase a₀).card := by
      rw [Finset.card_erase_of_mem haS]
      omega
    obtain ⟨P, hP, hc⟩ := Finset.exists_subset_card_eq haux
    have hn : a₀ ∉ P := fun haP => Finset.notMem_erase a₀ S (hP haP)
    exact ⟨insert a₀ P, Finset.insert_subset haS (hP.trans (Finset.erase_subset _ _)),
      Finset.mem_insert_self _ _, by rw [Finset.card_insert_of_notMem hn, hc]; omega⟩
  obtain ⟨P,hPS,haP,hP⟩ := hex
  have hPF : P ⊆ F' := hPS.trans (Finset.filter_subset _ _)
  let witness : ∀ b ∈ P, ∃ i ∈ recordsBetween I U U,
      I.src i = b.1 ∧ I.p i = I.p e ∧ I.q i = I.q e :=
    fun b hb => (Finset.mem_filter.mp (hPS hb)).2
  let recAt (b : V × ℕ) : E :=
    if b = a₀ then e else if hb : b ∈ P then (witness b hb).choose else e
  have hrec0 : recAt a₀ = e := by simp [recAt]
  have hrec (b : V × ℕ) (hb : b ∈ P) :
      recAt b ∈ recordsBetween I U U ∧ I.src (recAt b) = b.1 ∧
        I.p (recAt b) = I.p e ∧ I.q (recAt b) = I.q e := by
    by_cases hb0 : b = a₀
    · subst b
      rw [hrec0]
      exact ⟨he, rfl, rfl, rfl⟩
    · simpa only [recAt, ite_eq_right hb0, dite_eq_left hb] using (witness b hb).choose_spec
  let target (b : V × ℕ) : V × ℕ := (I.dst (recAt b), b.2)
  let rel (b c : V × ℕ) := Related G.windows G.basis G.lattice G.T (K * Dc) (target b) (target c)
  have hband (b : V × ℕ) (hb : b ∈ P) : b.2 ∈ bandPrimes G.T :=
    (Finset.mem_product.mp (hsub (hPF hb))).2
  let lab (b : V × ℕ) : Label G.T := if hb : b ∈ P then ⟨b.2, hband b hb⟩ else ell
  have hlab (b : V × ℕ) (hb : b ∈ P) : ((lab b : Label G.T) : ℕ) = b.2 := by
    simp only [lab, dite_eq_left hb]
  have horig (b : V × ℕ) (hb : b ∈ P) : compare G Dc b.1 (target b).1 (I.p e) (I.q e) := by
    obtain ⟨_, hs', hp, hq⟩ := hrec b hb
    have h := Diam.relatedMono G.windows G.basis G.lattice G.T G.diameter Dc
      (I.src (recAt b), I.p (recAt b)) (I.dst (recAt b), I.q (recAt b)) hdiam
      ⟨G.error _, G.rightFactor _, G.comparison (recAt b)⟩
    rwa [hs', hp, hq] at h
  have hf₁ : ((firstFailures G Dc K ell e).card : ℝ) ≤
      (primeCount G.T : ℝ) ^ (1 / 2 : ℝ) := by
    by_contra! h
    exact hfail (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_singleton_self _, Or.inl h⟩)
  have hf₂ : ((secondFailures G Dc K ell e).card : ℝ) ≤
      (primeCount G.T : ℝ) ^ (3 / 2 : ℝ) := by
    by_contra! h
    exact hfail (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_singleton_self _, Or.inr h⟩)
  have haBad : ((P.filter fun b => ¬ rel a₀ b).card : ℝ) ≤ P.card / 4 := by
    let f : V × ℕ → V × V × Label G.T := fun b => (b.1, (target b).1, lab b)
    have hf : (P.filter fun b => ¬ rel a₀ b).card ≤ (firstFailures G Dc K ell e).card := by
      apply Finset.card_le_card_of_injOn f
      · intro b hb
        obtain ⟨hbP, hbrel⟩ := Finset.mem_filter.mp hb
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change compare G Dc (I.src e) b.1 ell (lab b) ∧
          compare G Dc b.1 (target b).1 (I.p e) (I.q e) ∧
          ¬ compare G (K * Dc) (I.dst e) (target b).1 ell (lab b)
        rw [hlab b hbP]
        refine ⟨hcluster.2 a₀ ha' b (hPF hbP), horig b hbP, ?_⟩
        simpa only [rel, target, hrec0, a₀, SpFailuresSpec.compare] using hbrel
      · intro b hb c hc h
        exact Prod.ext (congrArg (fun x : V × V × Label G.T => x.1) h) (by
          simpa only [f, hlab b (Finset.mem_filter.mp hb).1, hlab c (Finset.mem_filter.mp hc).1]
            using congrArg (fun a : V × V × Label G.T => (a.2.2 : ℕ)) h)
    rw [hP]
    exact (show ((P.filter fun b => ¬ rel a₀ b).card : ℝ) ≤ _ by exact_mod_cast hf).trans
      (hf₁.trans hm1)
  have hall : (((P ×ˢ P).filter fun p => ¬ rel p.1 p.2).card : ℝ) ≤ (P.card : ℝ)^2 / 8 := by
    let f : (V × ℕ) × (V × ℕ) → V × V × V × V × Label G.T × Label G.T :=
      fun (b,c) => (b.1, c.1, (target b).1, (target c).1, lab b, lab c)
    have hf : ((P ×ˢ P).filter fun p => ¬ rel p.1 p.2).card ≤
        (secondFailures G Dc K ell e).card := by
      apply Finset.card_le_card_of_injOn f
      · rintro ⟨b,c⟩ hb
        obtain ⟨hbc, hrel⟩ := Finset.mem_filter.mp hb
        obtain ⟨hbP, hcP⟩ := Finset.mem_product.mp hbc
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change compare G Dc (I.src e) b.1 ell (lab b) ∧ compare G Dc b.1 c.1 (lab b) (lab c) ∧
          compare G Dc b.1 (target b).1 (I.p e) (I.q e) ∧
          compare G Dc c.1 (target c).1 (I.p e) (I.q e) ∧
          ¬ compare G (K * Dc) (target b).1 (target c).1 (lab b) (lab c)
        rw [hlab b hbP, hlab c hcP]
        exact ⟨hcluster.2 a₀ ha' b (hPF hbP), hcluster.2 b (hPF hbP) c (hPF hcP),
          horig b hbP, horig c hcP, hrel⟩
      · rintro ⟨b,c⟩ hb ⟨b',c'⟩ hc h
        obtain ⟨hbP,hcP⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
        obtain ⟨hbP',hcP'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hc).1
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
        · exact congrArg (fun a : V × V × V × V × Label G.T × Label G.T => a.1) h
        · simpa only [f, hlab b hbP, hlab b' hbP'] using
            congrArg (fun a : V × V × V × V × Label G.T × Label G.T => (a.2.2.2.2.1 : ℕ)) h
        · exact congrArg (fun a : V × V × V × V × Label G.T × Label G.T => a.2.1) h
        · simpa only [f, hlab c hcP, hlab c' hcP'] using
            congrArg (fun a : V × V × V × V × Label G.T × Label G.T => (a.2.2.2.2.2 : ℕ)) h
    rw [hP]
    exact (show ((((P ×ˢ P).filter fun p => ¬ rel p.1 p.2).card : ℕ) : ℝ) ≤ _ by exact_mod_cast hf).trans
      (hf₂.trans hm2)
  obtain ⟨W, hWP, haW, hW, hcommon⟩ := largeDegree P rel a₀ haP haBad hall
  rw [hP] at hW hcommon
  let Q := W.image target
  have hKD : 2 ≤ K * Dc := by nlinarith [G.diameter_ge]
  have hD : 2 ≤ Dn := hKD.trans ((le_mul_of_one_le_left (by linarith)
    (one_le_pow₀ (show 1 ≤ H by linarith [hmodel.1]))).trans hnext)
  have hQ : IsCluster G.windows G.basis G.lattice G.T Dn Q := by
    refine ⟨hD, ?_⟩
    intro x hx y hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    let O := P.filter fun p => rel b p ∧ rel c p
    let labs := O.image Prod.snd
    have hmultiplicity : (O.card : ℝ) ≤ (Dc + 2) * labs.card := by
      refine card_le_image_mul O (Prod.snd : V × ℕ → ℕ) (Dc + 2) ?_
      intro p hp
      exact (show ((O.filter fun a => a.2 = p).card : ℝ) ≤
        (labelMultiplicity F' p : ℝ) by
          exact_mod_cast Finset.card_le_card (fun a ha => Finset.mem_filter.mpr
            ⟨hPF (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
             (Finset.mem_filter.mp ha).2⟩)).trans
          (Diam.clusterMultiplicity G.windows G.basis G.lattice G.T Dc F' G.T_pos hcluster p)
    have hlabs : (H * (K * Dc)) ^ r < (labs.card : ℝ) := by
      have hmul : 2 * (Dc + 2) * (H * (K * Dc)) ^ r < (m : ℝ) := hm3
      have hco := hcommon b hb c hc
      change (m : ℝ) ≤ 2 * (O.card : ℝ) at hco
      by_contra! h
      nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ Dc + 2 by linarith [G.diameter_ge])]
    apply Diam.relatedMono G.windows G.basis G.lattice G.T _ _ _ _ hnext
    apply htri r le_rfl X G.windows G.lattice G.basis H (K * Dc) G.T (target b) (target c)
      labs hmodel hKD G.T_pos hlabs hlen
    intro p hp
    obtain ⟨a, haO, hap⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hba, hca⟩ := Finset.mem_filter.mp haO
    exact ⟨(target a).1, hap ▸ hba, hap ▸ Diam.related_symm hca⟩
  have hQsub : Q ⊆ members G U := by
    intro b hb
    obtain ⟨a, haW', rfl⟩ := Finset.mem_image.mp hb
    have h := (hrec a (hWP haW')).1
    have hh := (Finset.mem_filter.mp h).2.2
    exact Finset.mem_product.mpr ⟨hh, hband a (hWP haW')⟩
  have hQt : (I.dst e, (ell : ℕ)) ∈ Q := by
    simpa only [target, hrec0] using Finset.mem_image_of_mem target haW
  have hcardQ : W.card ≤ G.J₀ * Q.card := by
    apply Finset.card_le_mul_card_image W G.J₀
    intro y hy
    let f := fun b => I.reverse (recAt b)
    apply le_trans _ (G.multiplicity_le y.1 (I.q e) (I.p e))
    apply Finset.card_le_card_of_injOn f
    · intro b hb
      obtain ⟨hbW, hbY⟩ := Finset.mem_filter.mp hb
      obtain ⟨_, _, hp, hq⟩ := hrec b (hWP hbW)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (I.reverse_src _).trans (congrArg Prod.fst hbY),
        (I.reverse_p _).trans hq, (I.reverse_q _).trans hp⟩
    · intro b hb c hc heq
      obtain ⟨hbW, hbY⟩ := Finset.mem_filter.mp hb
      obtain ⟨hcW, hcY⟩ := Finset.mem_filter.mp hc
      have hr := I.reverse_involutive.injective heq
      have hlabel : (target b).2 = (target c).2 := congrArg Prod.snd (hbY.trans hcY.symm)
      exact Prod.ext ((hrec b (hWP hbW)).2.1.symm.trans
        ((congrArg I.src hr).trans (hrec c (hWP hcW)).2.1))
        hlabel
  have hlabelsW : (W.card : ℝ) ≤ (Dn + 2) * (Q.image Prod.snd).card := by
    calc
      _ ≤ (Dc + 2) * (W.image Prod.snd).card := by
        refine card_le_image_mul W (Prod.snd : V × ℕ → ℕ) (Dc + 2) ?_
        intro p _
        apply le_trans _ (Diam.clusterMultiplicity G.windows G.basis G.lattice G.T Dc F' G.T_pos hcluster p)
        exact_mod_cast Finset.card_le_card (fun b hb =>
          Finset.mem_filter.mpr ⟨hPF (hWP (Finset.mem_filter.mp hb).1), (Finset.mem_filter.mp hb).2⟩)
      _ ≤ _ := by
        have hDc : Dc ≤ K * Dc := le_mul_of_one_le_left (by linarith [G.diameter_ge]) hK
        have hKn : K * Dc ≤ Dn := (le_mul_of_one_le_left (by linarith)
          (one_le_pow₀ (show 1 ≤ H by linarith [hmodel.1]))).trans hnext
        rw [show Q.image Prod.snd = W.image Prod.snd by simp [Q, Finset.image_image, target, Function.comp_def]]
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hcardQ' : (W.card : ℝ) ≤ (G.J₀ : ℝ) * Q.card := by exact_mod_cast hcardQ
  exact ⟨F', hF', ha', hFF', Q, hQ, hQsub, hQt, by linarith,
    W, recAt, hWP.trans hPF, haW, hrec0, fun b hb => hrec b (hWP hb), rfl, by linarith⟩

theorem fineStep_conditional : fineStepStatement.{u,v,w,z} := by
  intro N k d X V E _ _ C G U A R c₁ cStar dStar Cmix t₀ loss hU hmix hd hm hC hN
    hAU hA₁ hB ht hR hsym hloss
  let I := G.incidence
  let B := U \ A
  let W := U \ reached I U R A 1
  let Z := U \ W
  have hWB : W ⊆ B := by
    intro v hv
    obtain ⟨hvU,hvR⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hvU, fun hvA => hvR (Finset.mem_union_left _ hvA)⟩
  have hAZ : A ⊆ Z := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨hAU hv, fun h => (Finset.mem_sdiff.mp (hWB h)).2 hv⟩
  have hW : W ⊆ U := Finset.sdiff_subset
  have hZ : Z ⊆ U := Finset.sdiff_subset
  have hno (e : E) (he : e ∈ R) (hsrc : I.src e ∈ W) : I.dst e ∈ B := by
    have hdU := (Finset.mem_filter.mp (hR he)).2.2
    refine Finset.mem_sdiff.mpr ⟨hdU, fun ha => ?_⟩
    apply (Finset.mem_sdiff.mp hsrc).2
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hsrc).1,
      I.reverse e, hsym e he, (I.reverse_src e).symm ▸ ha, I.reverse_dst e⟩
  let all := recordsBetween I U U
  let inside := recordsBetween I Z Z
  let outgoing := recordsBetween I W B
  let incoming := recordsBetween I B W
  have hinside : inside ⊆ all := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ h.1, hZ h.2⟩
  have hpartition : all \ inside ⊆ (all \ R) ∪ (outgoing ∪ incoming) := by
    intro e he
    obtain ⟨heAll, heNot⟩ := Finset.mem_sdiff.mp he
    by_cases hret : e ∈ R
    · obtain ⟨hu,hv⟩ := (Finset.mem_filter.mp heAll).2
      have h : I.src e ∈ W ∨ I.dst e ∈ W := by
        by_contra! hn
        exact heNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨hu, hn.1⟩, Finset.mem_sdiff.mpr ⟨hv, hn.2⟩⟩)
      apply Finset.mem_union_right
      rcases h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hno e hret h⟩)
      · have hb : I.dst (I.reverse e) ∈ B :=
          hno (I.reverse e) (hsym e hret) ((I.reverse_src e).symm ▸ h)
        rw [I.reverse_dst] at hb
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heAll,hret⟩)
  have hrev : incoming.card ≤ outgoing.card := by
    apply Finset.card_le_card_of_injOn I.reverse
    · intro e he
      have h := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (I.reverse_src e).symm ▸ h.2, (I.reverse_dst e).symm ▸ h.1⟩
    · exact fun _ _ _ _ h => I.reverse_involutive.injective h
  have hcount := (Finset.card_le_card hpartition).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hcount' : ((all \ inside).card : ℝ) ≤ ((all \ R).card : ℝ) +
      (outgoing.card : ℝ) + incoming.card := by exact_mod_cast hcount.trans_eq (Nat.add_assoc ..).symm
  have hins' : ((all \ inside).card : ℝ) = (all.card : ℝ) - inside.card := by
    rw [Finset.card_sdiff_of_subset hinside, Nat.cast_sub (Finset.card_le_card hinside)]
  have hr' : ((all \ R).card : ℝ) = (all.card : ℝ) - R.card := by
    rw [Finset.card_sdiff_of_subset hR, Nat.cast_sub (Finset.card_le_card hR)]
  rw [hins',hr'] at hcount'
  have hz₁ : c₁ * graphScale G ≤ (Z.card : ℝ) :=
    hA₁.trans (by exact_mod_cast Finset.card_le_card hAZ)
  have hdel := hU.2.2.2.2.2.2 Z hZ hz₁
  have hcard : (Z.card : ℝ) + W.card = U.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hW
  let n : ℝ := U.card
  let a : ℝ := W.card
  let b : ℝ := B.card
  let d : ℝ := density G U
  let p : ℝ := primeCount G.T
  let eps := Real.log (graphScale G) ^ (-40 : ℝ)
  have hbₙ : b ≤ n := by
    change (B.card : ℝ) ≤ U.card
    have hsub : B ⊆ U := Finset.sdiff_subset
    exact_mod_cast Finset.card_le_card hsub
  have ha₀ : 0 ≤ a := Nat.cast_nonneg _
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hrev' : (incoming.card : ℝ) ≤ outgoing.card := by exact_mod_cast hrev
  have hmix' := hmix W B
  change (outgoing.card : ℝ) ≤ Cmix * p^2 * (a*b/graphScale G + eps * Real.sqrt (a*b)) at hmix'
  change (all.card : ℝ) - R.card ≤ loss*n*p^2 at hloss
  change d * ((U.card : ℝ) - Z.card) * p^2 ≤ (all.card : ℝ) - inside.card at hdel
  rw [show (U.card : ℝ) - Z.card = a by dsimp [a]; linarith] at hdel
  have hscale : d * a ≤ 2 * Cmix * (a*b/graphScale G + eps * Real.sqrt (a*b)) + loss*n := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < p^2 by positivity)).mp
    calc
      d*a*p^2 ≤ (all.card : ℝ) - inside.card := hdel
      _ ≤ loss*n*p^2 + 2 * outgoing.card := by linarith
      _ ≤ _ := by nlinarith only [hmix']
  have hlinear : 2 * Cmix * (a*b/graphScale G) ≤ d*a/4 := by
    have hb' : b ≤ t₀*n := hB
    have hc := mul_le_mul_of_nonneg_left hb' (show 0 ≤ 2 * Cmix by positivity)
    have hh := (div_le_div_of_nonneg_right hc hN.le).trans
      (show 2*Cmix*(t₀*n)/graphScale G ≤ d/4 by convert ht using 1; ring)
    have hh' := mul_le_mul_of_nonneg_left hh ha₀
    convert hh' using 1 <;> ring
  have hbquad : (2*Cmix*eps)^2*b ≤ (2*Cmix*eps)^2*n :=
    mul_le_mul_of_nonneg_left hbₙ (sq_nonneg _)
  have hquad : 2*Cmix*eps*Real.sqrt (a*b) ≤ d*a/4 + 4*Cmix^2*eps^2*n/d := by
    have hsq := sq_nonneg (d * Real.sqrt a / 2 - 2*Cmix*eps*Real.sqrt b)
    rw [Real.sqrt_mul ha₀]
    have hsa := Real.sq_sqrt ha₀
    have hsb := Real.sq_sqrt hb₀
    have he : 2*Cmix*eps*(Real.sqrt a * Real.sqrt b) * d ≤
        d*a/4*d + 4*Cmix^2*eps^2*n := by
      calc
        _ ≤ (d * Real.sqrt a / 2)^2 + (2*Cmix*eps*Real.sqrt b)^2 := by
          nlinarith only [hsq]
        _ = d*a/4*d + (2*Cmix*eps)^2*b := by
          rw [mul_pow, div_pow, mul_pow, hsa, mul_pow, hsb]
          ring
        _ ≤ _ := by nlinarith only [hbquad]
    apply (mul_le_mul_iff_of_pos_right (show 0 < d from hd)).mp
    calc
      _ ≤ d*a/4*d + 4*Cmix^2*eps^2*n := he
      _ = _ := by field_simp [ne_of_gt (show 0 < d from hd)]
  change a ≤ (2*loss/d + 8*Cmix^2*eps^2/d^2)*n
  apply (mul_le_mul_iff_of_pos_right (show 0 < d from hd)).mp
  calc
    a*d ≤ 2*loss*n + 8*Cmix^2*eps^2*n/d := by
      simp only [div_eq_mul_inv] at hquad ⊢
      nlinarith only [show d*a ≤ 2*Cmix*(a*b/graphScale G) +
        2*Cmix*eps*Real.sqrt (a*b) + loss*n by convert hscale using 1; ring, hlinear, hquad]
    _ = _ := by field_simp [ne_of_gt (show 0 < d from hd)]

private theorem reached_subset {V E : Type*} (I : Incidence V E)
    (U seeds : Finset V) (R : Finset E) (h : seeds ⊆ U) (j : ℕ) :
    reached I U R seeds j ⊆ U := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact Finset.union_subset ih (Finset.filter_subset _ _)

private theorem subset_reached {V E : Type*} (I : Incidence V E)
    (U seeds : Finset V) (R : Finset E) (j : ℕ) :
    seeds ⊆ reached I U R seeds j := by
  induction j with
  | zero => exact Finset.Subset.refl _
  | succ j ih => exact ih.trans Finset.subset_union_left

private theorem goodRecordAt {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {V : Type w} {E : Type z}
    [Fintype V] [Fintype E] {C : PositionBounds}
    {G : ComparisonGraph X d V E C} {U : Finset V} {I : Finset ℕ}
    {cover : ℕ → Finset (Finset (V × ℕ))} {Dout : ℕ → ℝ}
    {exceptional : Finset (V × ℕ)} {K τ : ℝ} {ell : Label G.T}
    {R : Finset E} {e : E} {j : ℕ}
    (hR : goodRecords G U I cover Dout exceptional K τ ell R) (he : e ∈ R) (hj : j ∈ I) :
    e ∉ supportDiscarded G U ({0} : Finset ℕ) (fun _ => cover j) τ ell ∧
    e ∉ discarded G ({0} : Finset ℕ) (fun _ => Dout j) K ell := by
  obtain ⟨_,_,hs,hf⟩ := hR.2.2 e he
  constructor
  · intro h
    obtain ⟨heU, _, _, W, hW, hmem, hsmall⟩ := Finset.mem_filter.mp h
    exact hs (Finset.mem_filter.mpr ⟨heU,j,hj,W,hW,hmem,hsmall⟩)
  · intro h
    obtain ⟨_,_,_, hcutoff⟩ := Finset.mem_filter.mp h
    exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,hcutoff⟩)

set_option maxHeartbeats 1200000 in
private theorem matchLayersAt {k d r s : ℕ} (hedge : MatchEdgeAt.{u,v,w,z} k d r s) :
    MatchLayersAt.{u,v,w,z} k d r s := by
  intro N X V E _ _ C G U seeds coarse fine ell L D Dout cover exceptional
    H K ζ θ α c₂ c₀ c₁ cStar dStar Cmix t₀ loss Dstar B I m b f
    hmodel hJ hm hθ hθ₁ hα hα₁ hK hexpand hmix hd hC hN hlayer hcut ht
    hseed hseedC hseedF hcover hcoarse hζL hζf hfine₁ hfine₂ hζlast hstarC hstarD
    hgoodC hgoodF hlossC hlossF A assigned
  let J : ℝ := 2 * (G.J₀ : ℝ)
  have hJ₁ : 1 ≤ J := by
    have h : 1 ≤ G.J₀ := by exact_mod_cast hJ
    have h' : (1 : ℝ) ≤ (G.J₀ : ℝ) := by exact_mod_cast h
    dsimp [J]
    linarith
  have hJp : 0 < J := zero_lt_one.trans_le hJ₁
  let clusterAt := fun j v x => ∃ F ∈ eligible G U ζ (D j),
    (v, (ell : ℕ)) ∈ F ∧ x ≤ (F.card : ℝ)
  have heligible {F : Finset (V × ℕ)} {D₁ D₂ : ℝ} (h : D₁ ≤ D₂)
      (hF : F ∈ eligible G U ζ D₁) : F ∈ eligible G U ζ D₂ := by
    obtain ⟨hsub, hcl, hsize⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_filter.mpr ⟨hsub, ⟨hcl.1.trans h, fun p hp q hq =>
      Diam.relatedMono G.windows G.basis G.lattice G.T D₁ D₂ p q h (hcl.2 p hp q hq)⟩, hsize⟩
  have hmatch {R : Finset E} {τ x : ℝ} (hτ : 0 ≤ τ) {j : ℕ} (hj : j ∈ I)
      (hR : goodRecords G U I cover Dout exceptional K τ ell R) {e : E} (he : e ∈ R)
      (hsize : LargeMatch G H (Dout j) K r (τ*x)) (hsrc : clusterAt j (G.incidence.src e) x) :
      ∃ F ∈ cover j, ∃ Q, Matched G U ell e F Q (D (j+1)) ⌈τ*x⌉₊ ∧
        x ≤ (F.card : ℝ) ∧ ζ*m ≤ (F.card : ℝ) := by
    obtain ⟨F₀,hF₀,ha,hx⟩ := hsrc
    obtain ⟨hcover',hdiam,_,hnext,hlen⟩ := hcover j hj
    have hle := mul_le_mul_of_nonneg_left hx hτ
    have hceilLower := hle.trans (Nat.le_ceil (τ * (F₀.card : ℝ)))
    have hlarge : LargeMatch G H (Dout j) K r (⌈τ * (F₀.card : ℝ)⌉₊ : ℝ) :=
      ⟨hsize.1.trans_le hceilLower,
        hsize.2.1.trans (div_le_div_of_nonneg_right hceilLower (by norm_num)),
        hsize.2.2.1.trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hsize.1.le hceilLower 2) (by norm_num)),
        hsize.2.2.2.trans_le hceilLower⟩
    obtain ⟨F,hF,_,hle',Q,hQ,hsub,hanc,hcard,P,recAt,hP,haP,hrec0,hrec,hIQ,hlabs⟩ :=
      hedge G U H ζ (D j) (Dout j) K (D (j+1)) τ B ell e (cover j) F₀ hmodel
        hdiam hK hnext hlen hcover' hF₀ ha (hR.1 he) (goodRecordAt hR he hj).1
        (goodRecordAt hR he hj).2 hlarge
    have hceil : (⌈τ*x⌉₊ : ℝ) ≤ ⌈τ * (F₀.card : ℝ)⌉₊ := by
      exact_mod_cast Nat.ceil_mono hle
    have hF₀' := (Finset.mem_filter.mp hF₀).2.2
    exact ⟨F,hF,Q,⟨hQ,hsub,hanc,hceil.trans hcard,P,recAt,hP,haP,hrec0,hrec,hIQ,
      hceil.trans hlabs⟩, hx.trans (by exact_mod_cast hle'), hF₀'.trans (by exact_mod_cast hle')⟩
  have htarget {Q F : Finset (V × ℕ)} {e : E} {D' : ℝ} {n : ℕ}
      (hQ : Matched G U ell e F Q D' n) (hsize : ζ*m ≤ (Q.card : ℝ)) :
      Q ∈ eligible G U ζ D' :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ.2.1, hQ.1, hsize⟩
  have hprop {R : Finset E} {τ x : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {j : ℕ} (hj : j ∈ I)
      (hR : goodRecords G U I cover Dout exceptional K τ ell R)
      (hx : LargeMatch G H (Dout j) K r (τ*x)) (hζ : ζ*m ≤ τ*x/J)
      {old : Finset V} (hold : ∀ v ∈ old, clusterAt j v x) :
      ∀ v ∈ reached G.incidence U R old 1, clusterAt (j+1) v (τ*x/J) := by
    have hx₀ : 0 ≤ x := nonneg_of_mul_nonneg_right hx.1.le hτ
    have hratio : τ*x/J ≤ x := (div_le_iff₀ hJp).mpr
      ((mul_le_of_le_one_left hx₀ hτ₁).trans (le_mul_of_one_le_right hx₀ hJ₁))
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨F,hF,ha,hcard⟩ := hold v hv
      exact ⟨F,heligible (hcover j hj).2.2.1 hF, ha, hratio.trans hcard⟩
    · obtain ⟨_,e,he,hs,hdst⟩ := Finset.mem_filter.mp hv
      obtain ⟨F,_,Q,hQ,_,_⟩ := hmatch hτ.le hj hR he hx (hold _ hs)
      have hcard : τ*x/J ≤ (Q.card : ℝ) := (div_le_iff₀ hJp).mpr
        ((Nat.le_ceil _).trans (by simpa only [J, mul_comm (Q.card : ℝ)] using hQ.2.2.2.1))
      exact ⟨Q, htarget hQ (hζ.trans hcard), hdst ▸ hQ.2.2.1, hcard⟩
  have hc : ∀ j ≤ L, ∀ v ∈ reached G.incidence U coarse seeds j, clusterAt j v (b j) := by
    intro j
    induction j with
    | zero => exact fun _ => hseedF
    | succ j ih =>
      intro hj
      have hj' : j < L := by omega
      have hjI : j ∈ I := Finset.mem_range.mpr (by omega)
      have hb : b (j+1) = θ * b j / J := by
        dsimp [b, J]
        rw [pow_succ]
        ring
      rw [hb]
      have hζ : ζ*m ≤ b (j+1) := by
        rcases eq_or_lt_of_le hj with he | hl
        · rwa [he]
        · exact (hcoarse _ hl).1
      rw [hb] at hζ
      exact hprop hθ hθ₁ hjI hgoodC (hcoarse j hj').2 hζ (ih hj'.le)
  have hreach := (hlayer coarse hgoodC.1 hgoodC.2.1 hlossC).2 seeds hseed hseedC
  have hA := reached_subset G.incidence U seeds coarse hseed L
  have hA₁ := hcut.trans (hseedC.trans (show (seeds.card : ℝ) ≤ A.card by
    exact_mod_cast Finset.card_le_card (subset_reached G.incidence U seeds coarse L)))
  have hreachF := fineStep_conditional G U A fine c₁ cStar dStar Cmix t₀ loss hexpand hmix hd hm hC hN
    hA hA₁ hreach ht hgoodF.1 hgoodF.2.1 hlossF
  have hjL : L ∈ I := Finset.mem_range.mpr (by omega)
  have hjL' : L + 1 ∈ I := Finset.mem_range.mpr (by omega)
  have hcf : ∀ v ∈ assigned, clusterAt (L+1) v f :=
    hprop hα hα₁ hjL hgoodF hfine₁ hζf (hc L le_rfl)
  refine ⟨hreach, hc L le_rfl, hreachF, hcf, ?_⟩
  intro e he hs _
  obtain ⟨F,hF,Q,hQ,_,hFsize⟩ := hmatch hα.le hjL' hgoodF he hfine₂ (hcf _ hs)
  have hcard : α*f/J ≤ (Q.card : ℝ) :=
    (div_le_iff₀ hJp).mpr ((Nat.le_ceil _).trans (by simpa only [J, mul_comm (Q.card : ℝ)] using hQ.2.2.2.1))
  obtain ⟨hFsub,hFcl⟩ := (hcover (L+1) hjL').1.1 F hF
  have hFe : F ∈ eligible G U ζ (Dout (L+1)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hFsub,hFcl,hFsize⟩
  obtain ⟨P,recAt,_,_,_,_,_,hlabels⟩ := hQ.2.2.2.2
  exact ⟨F,hF,heligible hstarC hFe,Q,heligible hstarD (htarget hQ (hζlast.trans hcard)),
    hQ,(Nat.le_ceil _).trans hlabels⟩

theorem matchLayers_conditional : matchLayersStatement.{u,v,w,z} := by
  intro k d
  obtain ⟨r,s,hedge⟩ := matchEdge_conditional.{u,v,w,z} k d
  exact ⟨r,s,matchLayersAt hedge⟩

private theorem negativePower (S : ℝ) (hS : 0 ≤ S) (j : ℕ) :
    S ^ (-(j : ℝ)) = (S ^ j)⁻¹ := by
  rw [Real.rpow_neg hS, Real.rpow_natCast]

private theorem matchingBudget {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {X : FilteredNilmanifold N k} {V : Type w} {E : Type z}
    [Fintype V] [Fintype E] {C : PositionBounds} (G : ComparisonGraph X d V E C)
    {S P H D K x : ℝ} {r : ℕ}
    (hS : 2 ≤ S) (hP : 0 < P) (hPS : P ≤ S)
    (hm : S ^ (1000 : ℕ) ≤ (primeCount G.T : ℝ))
    (ht : 2 * (D + 2) * (H * (K * D)) ^ r ≤ P)
    (hx : (primeCount G.T : ℝ) / (P * S ^ (20 : ℕ)) ≤ x) :
    LargeMatch G H D K r x := by
  let m : ℝ := primeCount G.T
  let q := m ^ (1 / 4 : ℝ)
  have hS₀ : 0 < S := by linarith
  have hm₀ : 0 < m := (pow_pos hS₀ _).trans_le hm
  have hq₀ : 0 < q := Real.rpow_pos_of_pos hm₀ _
  have hq : S ^ (250 : ℕ) ≤ q := by
    have h := Real.rpow_le_rpow (pow_nonneg hS₀.le 1000) hm
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rwa [← Real.rpow_natCast_mul hS₀.le, show (↑(1000 : ℕ) : ℝ) * (1 / 4) =
      ↑(250 : ℕ) by norm_num, Real.rpow_natCast] at h
  have hqS : S ≤ q := by
    exact (calc S = S ^ (1 : ℕ) := (pow_one S).symm
                _ ≤ S ^ (250 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)).trans hq
  have h8 : (8 : ℝ) ≤ S ^ (229 : ℕ) := by
    calc
      8 = (2 : ℝ)^3 := by norm_num
      _ ≤ S^3 := pow_le_pow_left₀ (by norm_num) hS _
      _ ≤ S^229 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hqbig : 8 * S ^ (21 : ℕ) ≤ q := by
    calc
      _ ≤ S ^ (229 : ℕ) * S ^ (21 : ℕ) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = S ^ (250 : ℕ) := (pow_add S 229 21).symm
      _ ≤ q := hq
  have hqpow (j : ℕ) : q ^ j = m ^ ((1 / 4 : ℝ) * j) :=
    (Real.rpow_mul_natCast hm₀.le _ _).symm
  have hq4 : q ^ 4 = m := by
    rw [hqpow]
    norm_num
  have hq2 : q ^ 2 = m ^ (1 / 2 : ℝ) := by rw [hqpow]; norm_num
  have hq6 : q ^ 6 = m ^ (3 / 2 : ℝ) := by rw [hqpow]; norm_num
  have hq1 : 1 ≤ q := by linarith
  have hbig : 8 * q ^ 3 ≤ x := by
    calc
      8 * q ^ 3 ≤ m / (P * S ^ (20 : ℕ)) := by
        apply (le_div_iff₀ (mul_pos hP (pow_pos hS₀ _))).mpr
        calc
          _ ≤ (8 * q ^ 3) * (S * S ^ (20 : ℕ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPS (by positivity)) (by positivity)
          _ = (8 * S ^ (21 : ℕ)) * q ^ 3 := by rw [pow_succ']; ring
          _ ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right hqbig (by positivity)
          _ = m := by rw [← pow_succ', hq4]
      _ ≤ x := hx
  have hq23 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ hq1 (by norm_num)
  have hq13 : q ≤ q ^ 3 := by simpa using pow_le_pow_right₀ hq1 (show 1 ≤ 3 by omega)
  have hx₀ : 0 < x := (show 0 < 8*q^3 by positivity).trans_le hbig
  refine ⟨hx₀, ?_, ?_, ?_⟩
  · rw [← hq2]
    linarith
  · rw [← hq6]
    have h := pow_le_pow_left₀ (show 0 ≤ 8*q^3 by positivity) hbig 2
    nlinarith only [h, show 0 ≤ q^6 by positivity]
  · exact ht.trans_lt ((hPS.trans (hqS.trans hq13)).trans_lt (by linarith))

set_option maxHeartbeats 1700000 in
theorem matchSupported_conditional (support : supportStatement.{u,v,w,z}) :
    matchSupportedStatement.{u,v,w,z} := by
  intro k d
  obtain ⟨r,s,hedge⟩ := matchEdge_conditional.{u,v,w,z} k d
  have hlayers : MatchLayersAt.{u,v,w,z} k d r s := matchLayersAt hedge
  obtain ⟨A₀,q,c,a,hA₀,hq,hsupport⟩ := support k d s
  let A := A₀ * (3*r + 15)
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  intro N X V E _ _ C G U H D₀ R c₀ c₂ β c₁ cStar dStar Cmix t₀ L labels seeds
    n m S P hmodel hUne hT hR hH hdiam hD₀ hJ hVR hc₀ hc₂ hβ hPS hm hPh
    hlabels hlabelsC hseeds hexpand hmix hden hCm hCmR hreach hcut ht hβcut
  let ζ := S ^ (-(30 : ℝ))
  let α := S ^ (-(10 : ℝ))
  let B := R ^ (A₀ * (L + 3))
  let D := fun j : ℕ => D₀ * (H ^ q) ^ j
  let K := H ^ a
  let Dstar := H ^ c * D (L + 2)
  let I := Finset.range (L + 4)
  let Dbase := fun j : ℕ => if j ≤ L + 2 then D j else Dstar
  let Dout := fun j : ℕ => H ^ c * Dbase j
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hRB : R ≤ B := by
    dsimp only [B]
    have h : 1 ≤ A₀ * (L + 3) := Nat.succ_le_iff.mpr (by positivity)
    simpa only [pow_one] using pow_le_pow_right₀ hR₁ h
  have hB₂ : 2 ≤ B := hR.trans hRB
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have hpowP : B ^ (3*L + 3*r + 12) ≤ P := by
    dsimp only [B, P, A]
    rw [← pow_mul]
    apply pow_le_pow_right₀ hR₁
    have h : 3*L + 3*r + 12 ≤ (3*r+15)*(L+3) := by
      rw [Nat.mul_add]
      have h' := Nat.mul_le_mul_right L (show 3 ≤ 3*r+15 by omega)
      omega
    calc
      _ ≤ (A₀ * (L+3)) * ((3*r+15)*(L+3)) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have hp (j : ℕ) (hj : j ≤ 3*L + 3*r + 12) : B ^ j ≤ P :=
    (pow_le_pow_right₀ hB₁ hj).trans hpowP
  have hBP : B ≤ P := by simpa only [pow_one] using hp 1 (by omega)
  have hP₀ : 0 < P := hB₀.trans_le hBP
  have hS : 2 ≤ S := hB₂.trans (hBP.trans hPS)
  have hS₀ : 0 < S := by linarith
  have hS₁ : 1 ≤ S := by linarith
  have hm₀ : 0 < m := (pow_pos hS₀ _).trans_le hm
  have hN : 0 < graphScale G := div_pos G.Y_pos G.windows.length_pos
  have hd : 0 < density G U := (inv_pos.mpr hR₀).trans_le hden
  have hI : ∀ j ≤ L + 2, j ∈ I := fun j hj => Finset.mem_range.mpr (by omega)
  have hDout (j : ℕ) (hj : j ≤ L+2) : Dout j = H ^ c * D j := by
    simp only [Dout,Dbase,ite_eq_left hj]
  have hBH : B * G.T^3 ≤ G.windows.length :=
    (mul_le_mul_of_nonneg_right hBP (by positivity)).trans hPh
  obtain ⟨⟨hqB,hDs⟩,cover,exceptional,hcovers,_,_,hunions,_,θ,hθ,hθ₁,good,hgood,hgoodC,hgoodR⟩ :=
    hsupport G U H D₀ R c₀ c₂ β L labels seeds hmodel hUne hT hR hH hdiam hD₀
      hJ hVR hc₀ hc₂ hβ (hBP.trans hPS) hm hBH hlabels hlabelsC hseeds
  have hH₁ : 1 ≤ H := by linarith [hmodel.1]
  have hK₁ : 1 ≤ K := one_le_pow₀ hH₁
  have hK : K ≤ B := (pow_le_pow_right₀ hH₁ (show a ≤ q by omega)).trans hqB
  have hθ₀ : 0 < θ := (inv_pos.mpr hB₀).trans_le hθ
  have hαeq : α = (S ^ (10 : ℕ))⁻¹ := negativePower S hS₀.le 10
  have hζeq : ζ = (S ^ (30 : ℕ))⁻¹ := negativePower S hS₀.le 30
  have hα₀ : 0 < α := by rw [hαeq]; positivity
  have hα₁ : α ≤ 1 := by rw [hαeq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hS₁)
  have hDpos : 0 ≤ D₀ := by linarith [G.diameter_ge]
  have hDmon : Monotone D := fun i j hij =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hH₁) hij) hDpos
  have hDzero : D 0 = D₀ := by simp [D]
  have hDsBound : H ^ c * Dstar ≤ B := by
    have hj : L + 3 ∈ I := Finset.mem_range.mpr (by omega)
    have hnot : ¬ L + 3 ≤ L + 2 := by omega
    simpa only [Dout, Dbase, if_neg hnot] using (hDs (L+3) hj).2
  have hnext (j : ℕ) (hj : j ≤ L+1) : H ^ s * (K * Dout j) ≤ D (j+1) := by
    have hpows := pow_le_pow_right₀ hH₁ hq
    rw [hDout j (by omega)]
    calc
      _ = D j * H ^ (s+c+a) := by dsimp [K]; rw [pow_add,pow_add]; ring
      _ ≤ D j * H ^ q := mul_le_mul_of_nonneg_left hpows (by dsimp [D]; positivity)
      _ = _ := by dsimp [D]; rw [pow_succ]; ring
  have hthreshold (j : ℕ) (hj : j ∈ I) : (H * (K * Dout j)) ^ r ≤ B ^ (3*r) := by
    have hDo := (hDs j hj).2
    have hDo₀ : 0 ≤ Dout j := by
      dsimp [Dout,Dbase,Dstar,D]
      split <;> positivity
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc
      _ ≤ B * (B * B) := mul_le_mul (hH.trans hRB)
        (mul_le_mul hK hDo hDo₀ hB₀.le) (by positivity) hB₀.le
      _ = _ := by ring
  have htwo (y : ℝ) (hy : y ≤ B) : 2 * (y+2) ≤ B^3 := by
    nlinarith only [hy, hB₂, mul_nonneg (show 0 ≤ B-2 by linarith) (sq_nonneg (B+1))]
  have hthreshold' (j : ℕ) (hj : j ∈ I) : 2 * (Dout j + 2) * (H * (K * Dout j)) ^ r ≤ P := by
    have hDoj : 0 ≤ Dout j := by
      dsimp [Dout,Dbase,Dstar,D]
      split <;> positivity
    calc
      _ ≤ B^3 * B^(3*r) := mul_le_mul (htwo _ (hDs j hj).2) (hthreshold j hj) (by positivity) (by positivity)
      _ ≤ P := by rw [← pow_add]; exact hp _ (by omega)
  have hlen (j : ℕ) (hj : j ∈ I) : (H * (K * Dout j)) ^ r * G.T ^ 3 ≤ G.windows.length :=
    (mul_le_mul_of_nonneg_right ((hthreshold j hj).trans (hp _ (by omega))) (by positivity)).trans hPh
  have hJ₀ : 0 < (G.J₀ : ℝ) := by
    by_contra! h
    have hj : G.J₀ = 0 := by exact_mod_cast (le_antisymm h (Nat.cast_nonneg _))
    have he : (recordsBetween G.incidence U U).Nonempty := by
      by_contra hn
      have hh := Finset.not_nonempty_iff_eq_empty.mp hn
      have heq : density G U = 0 := by simp [density, edgeCount,hh]
      linarith
    obtain ⟨e,he⟩ := he
    have hh := G.multiplicity_le (G.incidence.src e) (G.incidence.p e) (G.incidence.q e)
    have ht' : 0 < multiplicity G.incidence (G.incidence.src e) (G.incidence.p e) (G.incidence.q e) :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl,rfl,rfl⟩⟩
    omega
  let J : ℝ := 2 * (G.J₀ : ℝ)
  have hJp : 0 < J := by dsimp [J]; positivity
  have hJB : J ≤ B^2 := by dsimp [J]; nlinarith [hJ.trans hRB, mul_nonneg (show 0 ≤ B-2 by linarith) hB₀.le]
  let b := fun j : ℕ => c₂ * (θ / J)^j * m
  let f := α * b L / J
  have hbase : (B^3)⁻¹ ≤ θ / J := by
    apply (le_div_iff₀ hJp).mpr
    calc
      _ ≤ (B^3)⁻¹*B^2 := mul_le_mul_of_nonneg_left hJB (by positivity)
      _ = B⁻¹ := by field_simp [hB₀.ne']
      _ ≤ θ := hθ
  have hb (j : ℕ) (hj : j ≤ L) : m / B^(3*L+1) ≤ b j := by
    have hb' : (B⁻¹ * ((B^3)⁻¹)^j) * m ≤ b j := by
      apply mul_le_mul_of_nonneg_right _ hm₀.le
      exact mul_le_mul ((inv_anti₀ hR₀ hRB).trans hc₂)
        (pow_le_pow_left₀ (by positivity) hbase j) (by positivity)
        ((inv_pos.mpr hR₀).trans_le hc₂).le
    calc
      _ ≤ m / B^(3*j+1) := div_le_div_of_nonneg_left hm₀.le (by positivity)
        (pow_le_pow_right₀ hB₁ (by omega))
      _ = (B⁻¹ * ((B^3)⁻¹)^j) * m := by
        rw [pow_add,pow_mul,inv_pow,pow_one]
        field_simp [hB₀.ne']
      _ ≤ _ := hb'
  let X₁ := B^(3*L+1)
  have hX : 0 < X₁ := by dsimp [X₁]; positivity
  have hXJ : X₁ * J ≤ B^(3*L+3) := by
    calc
      _ ≤ X₁*B^2 := mul_le_mul_of_nonneg_left hJB hX.le
      _ = _ := by dsimp [X₁]; rw [← pow_add]
  have hXJJ : X₁ * J * J ≤ B^(3*L+5) := by
    calc
      _ ≤ B^(3*L+3)*B^2 := mul_le_mul hXJ hJB hJp.le (by positivity)
      _ = _ := by rw [← pow_add]
  have hf : α*m/(X₁*J) ≤ f := by
    calc
      _ = (α * (m / X₁)) / J := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb L le_rfl) hα₀.le) hJp.le
  have hdenom : X₁ * J ≤ P := hXJ.trans (hp _ (by omega))
  have hfinest : α^2*m/(X₁*J) ≤ α*f := by
    convert mul_le_mul_of_nonneg_left hf hα₀.le using 1; ring
  have hzeta : ζ*m ≤ α^2*m/P := by
    rw [hζeq, hαeq]
    have hP' : P ≤ S^(10 : ℕ) := hPS.trans
      (by simpa using pow_le_pow_right₀ hS₁ (show 1 ≤ 10 by omega))
    have h' : S^ (10 : ℕ) * S^ (10 : ℕ) * P ≤ S^ (30 : ℕ) := calc
      _ ≤ S^ (10 : ℕ) * S^ (10 : ℕ) * S^ (10 : ℕ) :=
        mul_le_mul_of_nonneg_left hP' (by positivity)
      _ = _ := by ring
    convert div_le_div_of_nonneg_left hm₀.le (show 0 < S^ (10 : ℕ)*S^ (10 : ℕ)*P by positivity) h'
      using 1 <;> field_simp
  have hμ : m/(P*S^(20 : ℕ)) = α^2*m/P := by
    rw [hαeq]
    field_simp
  have hminB : α^2*m/P ≤ m/X₁ := by
    have hh : α^2*m ≤ m := mul_le_of_le_one_left hm₀.le (pow_le_one₀ hα₀.le hα₁)
    exact (div_le_div_of_nonneg_right hh hP₀.le).trans
      (div_le_div_of_nonneg_left hm₀.le hX (hp _ (by omega)))
  have hminCoarse (j : ℕ) (hj : j ≤ L) : α^2*m/P ≤ θ*b j := by
    have ht₀ : 0 ≤ b j := (div_nonneg hm₀.le hX.le).trans (hb j hj)
    calc
      _ ≤ m/(X₁*B) := (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left hm₀.le (pow_le_one₀ hα₀.le hα₁)) hP₀.le).trans
        (div_le_div_of_nonneg_left hm₀.le (mul_pos hX hB₀) (by
          dsimp [X₁]; rw [← pow_succ]; exact hp _ (by omega)))
      _ = B⁻¹ * (m/X₁) := by field_simp
      _ ≤ θ*b j := mul_le_mul hθ (hb j hj) (by positivity) hθ₀.le
  have hfineMin : α^2*m/P ≤ α*b L := by
    calc
      _ ≤ α*m/X₁ := by
        have hh : α^2*m ≤ α*m := mul_le_mul_of_nonneg_right
          (by nlinarith [mul_nonneg hα₀.le (show 0 ≤ 1-α by linarith)]) hm₀.le
        exact (div_le_div_of_nonneg_right hh hP₀.le).trans
          (div_le_div_of_nonneg_left (by positivity) hX (hp _ (by omega)))
      _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (hb L le_rfl) hα₀.le
  have hfineMin' : α^2*m/P ≤ α*f :=
    (div_le_div_of_nonneg_left (by positivity) (mul_pos hX hJp) hdenom).trans hfinest
  have hfinalMin : α^2*m/P ≤ α*f/J := by
    calc
      _ ≤ α^2*m/(X₁*J*J) := div_le_div_of_nonneg_left (by positivity)
        (mul_pos (mul_pos hX hJp) hJp) (hXJJ.trans (hp _ (by omega)))
      _ ≤ _ := by rw [div_mul_eq_div_div]; exact div_le_div_of_nonneg_right hfinest hJp.le
  have hlarge (j : ℕ) (hj : j ∈ I) {x : ℝ} (hx : α^2*m/P ≤ x) :
      LargeMatch G H (Dout j) K r x :=
    matchingBudget G hS hP₀ hPS hm (hthreshold' j hj) (hμ.trans_le hx)
  have hpre (j : ℕ) (hj : j ∈ Finset.range (L+2)) :
      coverAt G U ζ (D j) (Dout j) B (cover j) ∧
      G.diameter ≤ Dout j ∧ D j ≤ D (j+1) ∧ H^s*(K*Dout j) ≤ D (j+1) ∧
      (H*(K*Dout j))^r*G.T^3 ≤ G.windows.length := by
    have hj' := Finset.mem_range.mp hj
    have hDj : Dbase j = D j := ite_eq_left (by omega)
    obtain ⟨hcov, hsz,hF⟩ := hcovers j (hI _ (by omega))
    refine ⟨⟨hcov,hsz,?_⟩, ?_, hDmon (by omega), hnext j (by omega), hlen j (hI _ (by omega))⟩
    · change ∀ F ∈ eligible G U ζ (Dbase j), ∀ p ∈ F,
        ∃ F' ∈ cover j, p ∈ F' ∧ F.card ≤ F'.card at hF
      rwa [hDj] at hF
    · rw [hDout j (by omega)]
      have hDj₀ : D₀ ≤ D j := by simpa only [hDzero] using hDmon (Nat.zero_le j)
      exact hdiam.trans (hDj₀.trans
        (le_mul_of_one_le_left (by dsimp [D]; positivity) (one_le_pow₀ hH₁)))
  have hδ : S ^ (-(100 : ℝ)) ≤ α :=
    Real.rpow_le_rpow_of_exponent_le hS₁ (by norm_num)
  have hε : (S ^ (-(40 : ℝ)))^2 ≤ α := by
    rw [← Real.rpow_mul_natCast hS₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hS₁ (by norm_num)
  let loss := B*α + S ^ (-(100 : ℝ))
  have hloss : loss ≤ (B+1)*α := by dsimp [loss]; linarith only [hδ]
  have hloss₀ : 0 ≤ loss := by dsimp [loss]; positivity
  have hinvd : (density G U)⁻¹ ≤ B := ((inv_le_comm₀ hd hR₀).mpr hden).trans hRB
  have hCmixB : Cmix ≤ B := hCmR.trans hRB
  have hloseFine : 2*loss/density G U +
      8*Cmix^2*(S ^ (-(40 : ℝ)))^2/(density G U)^2 ≤ P*α := by
    have hfirst : 2*loss/density G U ≤ 2*(B+1)*α*B := by
      simp only [div_eq_mul_inv]
      have hh : 2*loss ≤ 2*(B+1)*α := by nlinarith only [hloss]
      exact mul_le_mul hh hinvd (inv_nonneg.mpr hd.le) (by positivity)
    have hsecond : 8*Cmix^2*(S ^ (-(40 : ℝ)))^2/(density G U)^2 ≤ 8*B^4*α := by
      rw [div_eq_mul_inv, ← inv_pow]
      calc
        _ ≤ (8*B^2*α)*B^2 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hCm hCmixB 2)
            (by norm_num)) hε (sq_nonneg _) (by positivity))
            (pow_le_pow_left₀ (by positivity) hinvd 2) (by positivity) (by positivity)
        _ = _ := by ring
    have hf' : 2*(B+1)*α*B ≤ B^4*α := by
      have hh := mul_le_mul_of_nonneg_right (htwo B le_rfl) (show 0 ≤ α*B by positivity)
      nlinarith only [hh, show 0 ≤ α*B by positivity]
    have h9 : 9 ≤ B^4 := by
      have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hB₂ 4
      norm_num at hh
      linarith
    have h9' : 9*B^4 ≤ P := calc
      _ ≤ B^4*B^4 := mul_le_mul_of_nonneg_right h9 (by positivity)
      _ ≤ P := by rw [← pow_add]; exact hp _ (by omega)
    exact (add_le_add (hfirst.trans hf') hsecond).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right h9' hα₀.le])
  have hlossP : loss ≤ P*α := by
    have hBP' : B+1 ≤ P := (show B+1 ≤ B^3 by linarith [htwo B le_rfl]).trans (hp _ (by omega))
    exact hloss.trans (mul_le_mul_of_nonneg_right hBP' hα₀.le)
  let I' := Finset.range (L+2)
  let D' := fun j => H^c * D j
  have hII' : I' ⊆ I := fun j hj => hI j (by have := Finset.mem_range.mp hj; omega)
  have hDoEq (j : ℕ) (hj : j ∈ I') : Dout j = D' j :=
    hDout j (by have := Finset.mem_range.mp hj; omega)
  have hgoodRestrict {τ : ℝ} {ell : Label G.T} {F : Finset E}
      (hF : goodRecords G U I cover Dout exceptional K τ ell F) :
      goodRecords G U I' cover D' exceptional K τ ell F := by
    refine ⟨hF.1,hF.2.1,?_⟩
    intro e he
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hF.2.2 e he
    refine ⟨h₁,h₂,?_,?_⟩
    · intro hh
      obtain ⟨he',j,hj,F',hF',hm',hs'⟩ := Finset.mem_filter.mp hh
      exact h₃ (Finset.mem_filter.mpr ⟨he',j,hII' hj,F',hF',hm',hs'⟩)
    · intro hh
      obtain ⟨he',j,hj,hf'⟩ := Finset.mem_filter.mp hh
      exact h₄ (Finset.mem_filter.mpr ⟨he',j,hII' hj,by simpa only [hDoEq j hj] using hf'⟩)
  refine ⟨q,c,a,θ,(inv_anti₀ hB₀ hBP).trans hθ,hθ₁,cover,exceptional,good,hgood,
    (div_le_div_of_nonneg_left hm₀.le hB₀ hBP).trans hgoodC,hqB.trans hBP,hDsBound.trans hBP,hunions,?_⟩
  intro ell hell
  obtain ⟨he, hseedsReg, hselect⟩ := hgoodR ell hell
  obtain ⟨coarse,hcgood,hcloss,hcloss'⟩ := hselect θ (by simp)
  obtain ⟨fine,hfgood,hfloss,_⟩ := hselect α (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let seed := (seeds ell).filter fun v => (v,ell) ∉ exceptional
  obtain ⟨hseed,_,hseedF⟩ := hseeds ell (hgood hell)
  have hseedU : seed ⊆ U := (Finset.filter_subset _ _).trans hseed
  have hseedElig (v : V) (hv : v ∈ seed) :
      ∃ F ∈ eligible G U ζ (D 0), (v,ell) ∈ F ∧ b 0 ≤ (F.card : ℝ) := by
    obtain ⟨F,hF,hvF,hcard,hcl⟩ := hseedF v (Finset.mem_filter.mp hv).1
    have hc : ζ*m ≤ c₂*m := by
      have hi : ζ ≤ R⁻¹ := by
        rw [hζeq]
        apply inv_anti₀ hR₀
        exact hRB.trans (hBP.trans (hPS.trans
          (by simpa using pow_le_pow_right₀ hS₁ (show 1 ≤ 30 by omega))))
      exact mul_le_mul_of_nonneg_right (hi.trans hc₂) hm₀.le
    refine ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, hDzero.symm ▸ hcl,
      hc.trans hcard⟩, hvF, ?_⟩
    simpa [b] using hcard
  have hcoarseLoss := (hcloss' rfl).trans hβcut
  have hstarCov : D' (L+1) ≤ Dstar :=
    mul_le_mul_of_nonneg_left (hDmon (by omega)) (by positivity)
  have hstarD : D (L+2) ≤ Dstar := le_mul_of_one_le_left (by dsimp [D]; positivity) (one_le_pow₀ hH₁)
  have hfζ : ζ*m ≤ f := hzeta.trans (hfineMin'.trans
    (mul_le_of_le_one_left
      (show 0 ≤ f from (div_nonneg (by positivity) (mul_nonneg hX.le hJp.le)).trans hf) hα₁))
  have hL : L ∈ I' := Finset.mem_range.mpr (by omega)
  have hL' : L+1 ∈ I' := Finset.mem_range.mpr (by omega)
  obtain ⟨hA,hclustC,hF,hclustF,hedges⟩ :=
    hlayers G U seed coarse fine ⟨ell,he⟩ L D D' cover exceptional H K ζ θ α c₂ c₀ c₁ cStar
      dStar Cmix t₀ loss Dstar B hmodel hJ₀ hm₀ hθ₀ hθ₁ hα₀ hα₁ hK₁
      hexpand hmix hd hCm hN hreach hcut ht hseedU hseedsReg hseedElig
      (fun j hj => by simpa only [hDoEq j hj] using hpre j hj)
      (fun j hj => by
        have hj' : j ∈ I' := Finset.mem_range.mpr (by omega)
        exact ⟨hzeta.trans (hminB.trans (hb j hj.le)),
          by simpa only [hDoEq j hj'] using hlarge j (hII' hj') (hminCoarse j hj.le)⟩)
      (hzeta.trans (hminB.trans (hb L le_rfl))) hfζ
      (by simpa only [hDoEq L hL] using hlarge L (hII' hL) hfineMin)
      (by simpa only [hDoEq _ hL'] using hlarge (L+1) (hII' hL') hfineMin')
      (hzeta.trans hfinalMin) hstarCov hstarD (hgoodRestrict hcgood) (hgoodRestrict hfgood)
      hcoarseLoss hfloss
  have hFineCards : α*m/P ≤ f :=
    (div_le_div_of_nonneg_left (by positivity) (mul_pos hX hJp) hdenom).trans hf
  refine ⟨he,coarse,fine,hseedsReg,hgoodRestrict hcgood,hgoodRestrict hfgood,hcloss' rfl,?_,
    hfloss.trans ?_,hA,?_,
    hF.trans (mul_le_mul_of_nonneg_right hloseFine (Nat.cast_nonneg _)),?_,?_⟩
  · intro τ R hgraph j hj e he' F hF ha hsize
    have hR : goodRecords G U I cover Dout exceptional K τ ⟨ell, he⟩ R := by
      rcases hgraph with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hcgood
      · exact hfgood
    have hj' : j ∈ I' := Finset.mem_range.mpr (by omega)
    have ⟨hc, hd, _, hn, hh⟩ := hpre j hj'
    obtain ⟨hs,hf⟩ := goodRecordAt hR he' (hII' hj')
    obtain ⟨F', hF', ha', hcard, Q, hQ⟩ :=
      hedge G U H ζ (D j) (Dout j) K (D (j+1)) τ B ⟨ell, he⟩ e (cover j) F
        hmodel hd hK₁ hn hh hc hF ha (hR.1 he') hs hf (hlarge j (hII' hj') hsize)
    exact ⟨F', hF', ha', hcard, Q, hQ⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlossP (Nat.cast_nonneg _)) (by positivity)
  · intro v hv
    obtain ⟨F,hF,hvF,hbF⟩ := hclustC v hv
    exact ⟨F,hF,hvF,hbF,(div_le_div_of_nonneg_left hm₀.le hX (hp _ (by omega))).trans
      ((hb L le_rfl).trans hbF)⟩
  · intro v hv
    obtain ⟨F,hF,hvF,hbF⟩ := hclustF v hv
    exact ⟨F,hF,hvF,hFineCards.trans hbF⟩
  · intro e he' hs hd'
    obtain ⟨F,hF,hFe,Q,hQ,hmatch,hl⟩ := hedges e he' hs hd'
    have hD' : D (L+2) ≤ B := by
      have h := (hDs (L+2) (hI _ (le_refl _))).1
      simpa only [Dbase, ite_eq_left (le_refl (L+2))] using h
    have hl' : α^2*m/P ≤ ((Q.image Prod.snd).card : ℝ) := by
      have hden' : X₁*J*B^3 ≤ P := (calc
        _ ≤ B^(3*L+3)*B^3 := mul_le_mul_of_nonneg_right hXJ (by positivity)
        _ = B^(3*L+6) := by rw [← pow_add]).trans (hp _ (by omega))
      calc
        _ ≤ α^2*m/(X₁*J*B^3) := div_le_div_of_nonneg_left (by positivity)
          (by positivity) hden'
        _ ≤ _ := by
          apply (div_le_iff₀ (show 0 < X₁*J*B^3 by positivity)).mpr
          have h1 := (div_le_iff₀ (mul_pos hX hJp)).mp (hfinest.trans hl)
          have h2 := mul_le_mul_of_nonneg_right (htwo _ hD')
            (show 0 ≤ ((Q.image Prod.snd).card : ℝ) * (X₁*J) by positivity)
          nlinarith only [h1,h2]
    have hceil : (⌈α^2*m/P⌉₊ : ℝ) ≤ ⌈α*f⌉₊ := by exact_mod_cast Nat.ceil_mono hfineMin'
    obtain ⟨hQcl,hQU,hanch,hcard,W,rr,hWF,hW,hre,hrecs,hIQ,hlabels⟩ := hmatch
    exact ⟨F,hF,hFe,Q,hQ,⟨hQcl,hQU,hanch,hceil.trans hcard,W,rr,hWF,hW,hre,hrecs,hIQ,
      hceil.trans hlabels⟩,hl'⟩

open Filter

private theorem squareLayerBound {t p : ℝ} {L : ℕ}
    (ht : 2 ≤ t) (hp : 0 < p) (hL : (L : ℝ) ≤ t ^ p) :
    (((L + 3)^2 : ℕ) : ℝ) ≤ t ^ (2*p+4) := by
  have ht₁ : 1 ≤ t := by linarith
  have hp₁ : 1 ≤ t ^ p := Real.one_le_rpow ht₁ hp.le
  have ht₂ : (4 : ℝ) ≤ t ^ (2 : ℕ) := by
    nlinarith [sq_nonneg (t - 2)]
  have hsum : (L : ℝ) + 3 ≤ t ^ (p + 2) := calc
    _ ≤ 4 * t ^ p := by linarith
    _ ≤ t ^ p * t ^ (2 : ℕ) := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left ht₂ (by positivity : 0 ≤ t ^ p)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]; norm_num
  rw [Nat.cast_pow, Nat.cast_add]
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ (t ^ (p+2)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hsum _
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      congr 1
      push_cast
      ring

theorem matchSpectral_conditional.{a,b,c,e,f}
    (support : supportStatement.{b,c,e,f}) (budget : supportBudgetStatement) :
    matchSpectralStatement.{a,b,c,e,f} := by
  intro k d
  obtain ⟨A, hA, hmatch⟩ := matchSupported_conditional.{b,c,e,f} support k d
  refine ⟨A, hA, ?_⟩
  intro ι l x N X V E _ _ C G R p hx hR hp hscales
  obtain ⟨C₀, hC₀, hEnv⟩ := hR
  obtain ⟨Q, t₀, hQ, hbudget⟩ := budget A C₀ (2*p+4) hC₀ (by positivity)
  refine ⟨Q, hQ, ?_⟩
  have ht : Tendsto (fun j => SpScaleSpec.tStar (x j)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx))
  filter_upwards [hscales, hEnv, ht.eventually_ge_atTop (max 2 t₀)] with j hs hRj htj
  obtain ⟨hR₂, hS, hST, hTh, hm⟩ := hs
  intro U H D₀ c₀ c₂ β c₁ cStar dStar Cmix t₁ L labels seeds n m P hL
    hmodel hU hH hdiam hD₀ hJ hVR hc₀ hc₂ hβ hlabels hlabelsC hseeds
    hUmax hmix hd hCm hCmR hlayers hcut hmixcut hβcut
  let t := SpScaleSpec.tStar (x j)
  have ht₂ : 2 ≤ t := (le_max_left _ _).trans htj
  have hRenv : R j ≤ Real.exp (t ^ C₀) := (le_abs_self _).trans hRj
  have hLL := squareLayerBound ht₂ hp hL
  obtain ⟨hPe, hPS, hPh⟩ :=
    hbudget t (R j) _ _ _ ((L+3)^2) ((le_max_right _ _).trans htj)
      hR₂ hRenv hLL hS hST hTh
  have hP : P ≤ R j ^ (A * ((L + 3)^2 + 3)) :=
    pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have hT : 1 ≤ (G j).T := by
    have hAP : 1 ≤ A * (L+3)^2 := Nat.succ_le_iff.mpr (by positivity)
    have hRP : R j ≤ P := by
      simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ R j) hAP
    exact (by linarith : 1 ≤ R j).trans (hRP.trans (hP.trans (hPS.trans hST)))
  refine ⟨hP.trans hPe, ?_⟩
  exact hmatch (G j) U H D₀ (R j) c₀ c₂ β c₁ cStar dStar Cmix t₁ L labels seeds
    hmodel hU hT hR₂ hH hdiam hD₀ hJ hVR hc₀ hc₂ hβ (hP.trans hPS) hm
    ((mul_le_mul_of_nonneg_right hP (by positivity)).trans hPh)
    hlabels hlabelsC hseeds hUmax hmix hd hCm hCmR hlayers hcut hmixcut hβcut

theorem fineStep : fineStepStatement.{u,v,w,z} :=
  fineStep_conditional

theorem matchEdge : matchEdgeStatement.{u,v,w,z} :=
  matchEdge_conditional

theorem matchLayers : matchLayersStatement.{u,v,w,z} :=
  matchLayers_conditional

theorem matchSupported : matchSupportedStatement.{u,v,w,z} :=
  matchSupported_conditional.{u,v,w,z} SpSupport.selectSupport.{u,v,w,z}

theorem matchSpectral.{idx,grp,alg,vert,edge} : matchSpectralStatement.{idx,grp,alg,vert,edge} :=
  matchSpectral_conditional.{idx,grp,alg,vert,edge} SpSupport.selectSupport.{grp,alg,vert,edge}
    SpSupport.supportBudget

end

end LocalUniformity.SpMatch
