import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FilteredSimpleMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionCones
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.FilteredSimpleMap
open SimpleMaps Subdivision
open scoped MonoidAlgebra
open private onRows from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SubdivisionCones
open private joinRows joinBasis shiftExists succAll from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps
variable {G : Type} [Group G]

private lemma low_zero {n : ℕ} {l : Fin n → ℕ} {x : Fin n → ℤ[G]} :
    Low l 0 x ↔ x = 0 :=
  ⟨fun h => funext fun k => h k (Nat.zero_le _), by rintro rfl k _; rfl⟩

private lemma low_map {n m : ℕ} {l : Fin n → ℕ} {r : Fin m → ℕ}
    (d : (Fin n → ℤ[G]) →ₗ[ℤ[G]] (Fin m → ℤ[G]))
    (h : ∀ b k, l b < r k → d (Pi.single b 1) k = 0)
    {j : ℕ} {x} (hx : Low l j x) : Low r j (d x) := by
  intro k hk
  rw [onRows]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : j ≤ l b
  · rw [hx b hb, zero_mul]
  · rw [h b k (by omega), mul_zero]

private def ExactMod (T : Chains G) (L : Levels T) (j : ℕ) :=
  ∀ i (x : T.V (i+1)), Low (L i) j (T.d i x) →
    ∃ y, Low (L (i+1)) j (x - T.d (i+1) y)

private lemma descend (T : Chains G) (L : Levels T) (N : ℕ)
    (bound : ∀ i b, L i b ≤ N)
    (step : ∀ i j (x : T.V (i+1)), Low (L (i+1)) (j+1) x →
      Low (L i) j (T.d i x) → ∃ y, Low (L (i+1)) j (x - T.d (i+1) y))
    (j : ℕ) : ExactMod T L j := by
  intro i x hx
  suffices ∀ n (z : T.V (i+1)), Low (L (i+1)) n z → Low (L i) j (T.d i z) →
      ∃ y, Low (L (i+1)) j (z - T.d (i+1) y) from
    this (N+1) x (fun k hk => by have := bound (i+1) k; omega) hx
  intro n
  induction n with
  | zero =>
    intro z hz _
    exact ⟨0, by rw [map_zero, sub_zero]; exact fun k _ => hz k (Nat.zero_le _)⟩
  | succ n ih =>
    intro z hz hd
    by_cases hn : n < j
    · exact ⟨0, by rw [map_zero, sub_zero]; exact fun k hk => hz k (by omega)⟩
    obtain ⟨y,hy⟩ := step i n z hz (fun k hk => hd k (by omega))
    obtain ⟨w,hw⟩ := ih _ hy (by rw [map_sub,T.dd,sub_zero]; exact hd)
    exact ⟨y+w, by rw [map_add,← sub_sub]; exact hw⟩

private lemma exact_of_mod (T : Chains G) (L : Levels T) (h : ExactMod T L 0) :
    ∀ i, LinearMap.ker (T.d i) = LinearMap.range (T.d (i+1)) := by
  intro i
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_range]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := h i x (low_zero.mpr hx)
    exact ⟨y,(sub_eq_zero.mp (low_zero.mp hy)).symm⟩
  · rintro ⟨y,rfl⟩
    exact T.dd i y

set_option maxHeartbeats 1800000 in
private lemma layers (N : ℕ) (T : Chains G) (L : Levels T) (w : Weights T)
    (bound : ∀ i b, L i b ≤ N)
    (down : ∀ i b k, L (i+1) b < L i k → T.d i (Pi.single b 1) k = 0)
    (entry : ∀ i b k, L (i+1) b = L i k →
      Integral (w (i+1) b) (w i k) (T.d i (Pi.single b 1) k))
    (ex : ∀ j, ExactMod T L j) :
    IntegralFiltration (BasedComplex.ofBounded T.r T.bounded T.d (exact_of_mod T L (ex 0))) := by
  classical
  induction N generalizing T with
  | zero =>
    apply IntegralFiltration.ofEntries _ w
    intro i b k
    exact entry i b k (by have := bound (i+1) b; have := bound i k; omega)
  | succ N ih =>
    -- Divide out the bottom layer. Restriction to the remaining coordinates
    -- intertwines the boundaries since the discarded rows cannot increase level.
    let S (i) := {k : Fin (T.r i) // 1 ≤ L i k}
    let r (i) := Fintype.card (S i)
    let e (i) : Fin (r i) ≃ S i := (Fintype.equivFin _).symm
    let b (i) : Fin (r i) ↪ Fin (T.r i) := (e i).toEmbedding.trans (Function.Embedding.subtype _)
    have pos (i k) : 1 ≤ L i (b i k) := (e i k).property
    have hit (i k) (h : 1 ≤ L i k) : k ∈ Set.range (b i) := by
      obtain ⟨t,ht⟩ := (e i).surjective ⟨k,h⟩
      exact ⟨t,congrArg Subtype.val ht⟩
    have bd : ∃ l h : ℤ, ∀ i, i < l ∨ h < i → r i = 0 := by
      obtain ⟨l,h,ht⟩ := T.bounded
      refine ⟨l,h,fun i hi => Nat.eq_zero_of_not_pos fun hp => ?_⟩
      have hk := (b i ⟨0,hp⟩).isLt
      have := ht i hi
      omega
    let V (i) := Fin (r i) → ℤ[G]
    let p (i) : T.V i →ₗ[ℤ[G]] V i := LinearMap.pi fun k => LinearMap.proj (b i k)
    let s (i) : V i →ₗ[ℤ[G]] T.V i := LinearMap.pi fun k =>
      if hk : 1 ≤ L i k then LinearMap.proj ((e i).symm ⟨k,hk⟩) else 0
    have ps (i) (x : V i) : p i (s i x) = x := by
      funext k
      change (if hk : 1 ≤ L i (b i k) then LinearMap.proj ((e i).symm ⟨b i k,hk⟩)
        else (0 : V i →ₗ[ℤ[G]] ℤ[G])) x = x k
      rw [dite_eq_left (pos i k)]
      change x ((e i).symm (e i k)) = x k
      rw [Equiv.symm_apply_apply]
    let d (i) := p i ∘ₗ T.d i ∘ₗ s (i+1)
    have comm (i) (x : T.V (i+1)) : d i (p (i+1) x) = p i (T.d i x) := by
      have hz : Low (L (i+1)) 1 (s (i+1) (p (i+1) x) - x) := by
        intro k hk
        obtain ⟨t,rfl⟩ := hit _ _ hk
        exact sub_eq_zero.mpr (congrFun (ps _ (p (i+1) x)) t)
      have h := low_map (T.d i) (down i) hz
      rw [map_sub] at h
      exact funext fun k => sub_eq_zero.mp (h _ (pos i k))
    have dd (i) (x : V (i+1+1)) : d i (d (i+1) x) = 0 := by
      rw [← ps _ x,comm,comm,T.dd,map_zero]
    let B : Chains G := ⟨r,bd,d,dd⟩
    let M : Levels B := fun i k => L i (b i k) - 1
    have low (i j) (x : T.V i) : Low (M i) j (p i x) ↔ Low (L i) (j+1) x := by
      constructor
      · intro h k hk
        obtain ⟨t,rfl⟩ := hit i k (by omega)
        exact h t (by unfold M; omega)
      · intro h k hk
        exact h (b i k) (by unfold M at hk; have := pos i k; omega)
    have exB (j) : ExactMod B M j := by
      intro i x hx
      change Low (M i) j (p i (T.d i (s (i+1) x))) at hx
      obtain ⟨y,hy⟩ := ex (j+1) i _ ((low i j _).mp hx)
      have h := (low _ j _).mpr hy
      rw [map_sub,ps,← comm] at h
      exact ⟨p _ y,h⟩
    have coeff (i) (a : Fin (r (i+1))) (k : Fin (r i)) :
        B.d i (Pi.single a 1) k = T.d i (Pi.single (b (i+1) a) 1) (b i k) := by
      have hp : p (i+1) (Pi.single (b (i+1) a) 1) = Pi.single a 1 := by
        funext t
        change (Pi.single (b (i+1) a) 1 : T.V (i+1)) (b (i+1) t) = _
        simp [Pi.single_apply]
      exact congrFun (hp ▸ comm i (Pi.single (b (i+1) a) 1) :
        d i (Pi.single a 1) = p i (T.d i (Pi.single (b (i+1) a) 1))) k
    have hb := ih B M (fun i k => w i (b i k))
      (fun i k => by unfold M; have := bound i (b i k); omega)
      (by intro i a k h; rw [coeff]; apply down; unfold M at h; omega)
      (by
        intro i a k h
        change Fin (r (i+1)) at a
        change Fin (r i) at k
        rw [coeff]
        apply entry
        unfold M at h
        have := pos (i+1) a
        have := pos i k
        omega) exB
    refine IntegralFiltration.ofProjection hb b (fun i x k => congrFun (comm i x) k) w ?_
    intro i a ha k hk
    exact entry i a k (by
      have := mt (hit _ _) ha
      have := mt (hit _ _) hk
      omega)

variable {C D : Chains G} {a : SimpleMaps.Map C D}
  {l : Levels C} {m : Levels D} {u : Weights C} {v : Weights D}

private lemma graded (h : Criteria a l m u v) (i : ℤ) (j : ℕ)
    (x : D.V (i+1+1)) (c : C.V (i+1))
    (hx : Low (m (i+1+1)) (j+1) x) (hc : Low (l (i+1)) (j+1) c)
    (hz : Low (m (i+1)) j (D.d (i+1) x + a.app (i+1) c)) :
    ∃ (w : D.V (i+1+1+1)) (b : C.V (i+1+1)),
      Low (m (i+1+1)) j (x - (D.d (i+1+1) w + a.app (i+1+1) b)) ∧
      Low (l (i+1)) j (c - -C.d (i+1) b) := by
  have hc' := h.faithful (i+1) j c (-x) hc
    (fun k hk => by rw [Pi.neg_apply,hx k hk,neg_zero])
    (by rw [map_neg,sub_neg_eq_add,add_comm (a.app _ _)]; exact hz)
  have ha := low_map (a.app (i+1)) (h.filtered _) hc'
  have hd : Low (m (i+1)) j (D.d (i+1) x) := by
    intro k hk
    simpa only [Pi.add_apply,ha k hk,add_zero] using hz k hk
  obtain ⟨b,w,hb,_,hw⟩ := h.onto (i+1) j x hx hd
  refine ⟨w,b,by rw [add_comm (D.d _ _),← sub_sub]; exact hw,?_⟩
  intro k hk
  rw [Pi.sub_apply,hc' k hk,Pi.neg_apply,onRows]
  have hs : ∑ t, b t * C.d (i+1) (Pi.single t 1) k = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : j+1 ≤ l (i+1+1) t
    · rw [hb t ht,zero_mul]
    · rw [h.strict _ t k (by omega),mul_zero]
  rw [hs,neg_zero,sub_zero]

private lemma integral_zero (p q : Transport.Weight G) : Integral p q 0 := ⟨0,by simp⟩

set_option maxHeartbeats 2400000 in
theorem comparison : comparisonSpec := by
  intro G _ C D a l m u v h
  obtain ⟨N,hl,hm⟩ := h.bound
  let r (i : ℤ) := D.r i + C.r (i-1)
  have hr : ∃ p q : ℤ, ∀ i, i < p ∨ q < i → r i = 0 := by
    obtain ⟨p,q,hc⟩ := C.bounded
    obtain ⟨s,t,hd⟩ := D.bounded
    refine ⟨min p s,max (q+1) t, fun i hi => ?_⟩
    unfold r
    rw [hc _ (by omega),hd _ (by omega)]
  let σ (i : ℤ) := finSumFinEquiv.trans
    (finCongr (show D.r (i+1) + C.r i = r (i+1) by simp [r]))
  let E (i) := joinRows (G := G) (σ i)
  obtain ⟨d,hd⟩ := shiftExists
    (fun i => (Fin (r (i+1)) → ℤ[G]) →ₗ[ℤ[G]] (Fin (r i) → ℤ[G]))
    (fun i => (E i).toLinearMap ∘ₗ DeckSpec.coneD (C.d i) (D.d (i+1)) (a.app (i+1))
      ∘ₗ (E (i+1)).symm.toLinearMap)
  have db (i : ℤ) x c : d (i+1) (E (i+1) (x,c)) =
      E i (D.d (i+1) x + a.app (i+1) c,-C.d i c) := by
    rw [hd]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    rfl
  have dd : ∀ i x, d i (d (i+1) x) = 0 := by
    apply succAll
    intro i x
    obtain ⟨⟨y,c⟩,rfl⟩ := (E (i+1+1)).surjective x
    rw [db,db,map_add,D.dd,a.comm,map_neg,map_neg,C.dd]
    simp
  let T : Chains G := ⟨r,hr,d,dd⟩
  obtain ⟨L,hL⟩ := shiftExists (fun i => Fin (r i) → ℕ)
    (fun i k => Sum.elim (m (i+1)) (l i) ((σ i).symm k))
  obtain ⟨W,hW⟩ := shiftExists (fun i => Fin (r i) → Transport.Weight G)
    (fun i k => Sum.elim (v (i+1)) (u i) ((σ i).symm k))
  have ev (i x c k) : E i (x,c) (σ i k) = Sum.elim x c k := by
    change Sum.elim x c ((σ i).symm (σ i k)) = _
    rw [Equiv.symm_apply_apply]
  have bound : ∀ i k, L i k ≤ N := by
    apply succAll
    intro i k
    obtain ⟨k,rfl⟩ := (σ i).surjective k
    simp only [hL,Equiv.symm_apply_apply]
    cases k with
    | inl b => exact hm _ b
    | inr b => exact hl _ b
  have low (i j x c) : Low (L (i+1)) j (E i (x,c)) ↔
      Low (m (i+1)) j x ∧ Low (l i) j c := by
    constructor
    · intro H
      constructor
      · intro k hk
        simpa only [ev,Sum.elim_inl] using H (σ i (.inl k))
          (by simp only [hL,Equiv.symm_apply_apply]; exact hk)
      · intro k hk
        simpa only [ev,Sum.elim_inr] using H (σ i (.inr k))
          (by simp only [hL,Equiv.symm_apply_apply]; exact hk)
    · rintro ⟨hx,hc⟩ k
      obtain ⟨k,rfl⟩ := (σ i).surjective k
      simp only [ev,hL,Equiv.symm_apply_apply]
      cases k with
      | inl b => exact hx b
      | inr b => exact hc b
  have ex : ∀ j, ExactMod T L j := by
    apply descend T L N bound
    apply succAll
    intro i j z
    obtain ⟨⟨x,c⟩,rfl⟩ := (E (i+1)).surjective z
    change _ → Low _ _ (d (i+1) _) → ∃ y, Low _ _ (_ - d (i+1+1) y)
    rw [low,db,low]
    rintro ⟨hx,hc⟩ ⟨hz,_⟩
    obtain ⟨w,b,hw,hb⟩ := graded h i j x c hx hc hz
    refine ⟨E (i+1+1) (w,b),?_⟩
    rw [db,← map_sub,Prod.mk_sub_mk,low]
    exact ⟨hw,hb⟩
  have entries : ∀ i b k,
      (L (i+1) b < L i k → d i (Pi.single b 1) k = 0) ∧
      (L (i+1) b = L i k → Integral (W (i+1) b) (W i k) (d i (Pi.single b 1) k)) := by
    apply succAll
    intro i b k
    obtain ⟨b,rfl⟩ := (σ (i+1)).surjective b
    obtain ⟨k,rfl⟩ := (σ i).surjective k
    simp only [hL,hW,Equiv.symm_apply_apply]
    have sl := (joinBasis (G := G) (σ (i+1))).1
    have sr := (joinBasis (G := G) (σ (i+1))).2
    cases b with
    | inl b =>
      rw [← sl,db,map_zero,add_zero,map_zero,neg_zero,ev]
      cases k with
      | inl k => exact ⟨h.weak _ b k,h.diffEntry _ b k⟩
      | inr k => exact ⟨fun _ => rfl,fun _ => integral_zero _ _⟩
    | inr b =>
      rw [← sr,db,map_zero,zero_add,ev]
      cases k with
      | inl k => exact ⟨h.filtered _ b k,h.mapEntry _ b k⟩
      | inr k =>
        simp only [Sum.elim_inr,Pi.neg_apply]
        constructor
        · intro hk
          rw [h.strict _ b k hk.le,neg_zero]
        · intro hk
          rw [h.strict _ b k hk.le,neg_zero]
          exact integral_zero _ _
  have hf := layers N T L W bound (fun i b k => (entries i b k).1)
    (fun i b k => (entries i b k).2) ex
  exact coneZero (a := a) ⟨E,fun i => ⟨σ i,joinBasis _⟩,db⟩ hf

end IndexGeometry.TOP08.FilteredSimpleMap
