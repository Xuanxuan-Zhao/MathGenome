import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarization
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumePolynomial
open MeasureTheory MvPolynomial
open scoped NNReal
noncomputable section
universe u
namespace A056.Geometry

abbrev GPolarization.mixedVolume {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} (K : Fin n → ConvexBody V) : ℝ :=
  A056.Geometry.mixedVolume K

variable {n m : ℕ}

private lemma enumerate (d : Fin m →₀ ℕ) (hd : n = ∑ i ∈ d.support, d i) :
    ∃ f : Fin n → Fin m, d = ∑ j, Finsupp.single (f j) 1 := by
  let l := d.toMultiset.toList
  have hl : n = l.length := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    exact hd
  rw [hl]
  refine ⟨l.get, ?_⟩
  have aux (a : List (Fin m)) :
      (a.map (fun i => Finsupp.single i (1 : ℕ))).sum = Multiset.toFinsupp (a : Multiset _) := by
    induction a with
    | nil => simp
    | cons i a ih =>
      rw [List.map_cons, List.sum_cons, ih, show (↑(i :: a) : Multiset _) = {i} + (a : Multiset _) by simp, map_add, Multiset.toFinsupp_singleton]
  rw [← List.sum_ofFn, show List.ofFn (fun j => Finsupp.single (l.get j) (1 : ℕ)) =
    l.map (fun i => Finsupp.single i (1 : ℕ)) by exact (List.map_ofFn (f := l.get) (g := fun i => Finsupp.single i (1 : ℕ))).symm.trans (by rw [List.ofFn_get]), aux]
  simp [l]

-- Choose one ordering for each monomial. The weights need not yet be symmetric.
private lemma ordered (p : MvPolynomial (Fin m) ℝ) (hp : p.IsHomogeneous n) :
    ∃ W : (Fin n → Fin m) → ℝ, ∀ t : Fin m → ℝ,
      eval t p = ∑ f, (∏ j, t (f j)) * W f := by
  classical
  choose g hg using fun d : ↥p.support => enumerate d.val (hp.degree_eq_sum_deg_support d.property)
  refine ⟨fun f => ∑ d : ↥p.support, if g d = f then p.coeff d.val else 0, fun t => ?_⟩
  conv_lhs => rw [p.as_sum, ← Finset.sum_attach, map_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  apply Finset.sum_congr rfl
  intro d _
  rw [show monomial d.val (p.coeff d.val) = C (p.coeff d.val) * ∏ j, X (g d j) from
    (congrArg (fun e => monomial e (p.coeff d.val)) (hg d)).trans
      (monomial_sum_index _ _ _)]
  simp [mul_ite, mul_comm]

private def full (n : ℕ) : Fin n →₀ ℕ := ∑ i, Finsupp.single i 1

-- Only bijective index maps contribute to the squarefree coefficient.
private lemma extract (W : (Fin n → Fin n) → ℝ) :
    (∑ f : Fin n → Fin n, C (W f) * ∏ j, X (f j)).coeff (full n) =
      ∑ e : Equiv.Perm (Fin n), W e := by
  classical
  rw [coeff_sum]
  symm
  apply Fintype.sum_of_injective (fun e : Equiv.Perm (Fin n) => ⇑e)
    (fun _ _ h => Equiv.ext (congrFun h))
  · intro f hf
    have ne : (∑ j, Finsupp.single (f j) (1 : ℕ)) ≠ full n := by
      intro h
      apply hf
      have sur : Function.Surjective f := by
        intro i
        by_contra! hi
        have he := DFunLike.congr_fun h i
        simp [full, Finsupp.finsetSum_apply, Finsupp.single_apply, hi] at he
      exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur,rfl⟩),rfl⟩
    change (C (W f) * ∏ j, monomial (Finsupp.single (f j) 1) 1).coeff (full n) = _
    rw [← monomial_sum_index, coeff_monomial, ite_eq_right ne]
  · intro e
    change _ = (C (W e) * ∏ j, monomial (Finsupp.single (e j) 1) 1).coeff (full n)
    rw [← monomial_sum_index, Equiv.sum_comp e (fun i => Finsupp.single i (1 : ℕ))]
    simp [full]


variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private lemma mixed_coeff (K : Fin n → ConvexBody V) (q : MvPolynomial (Fin n) ℝ)
    (hq : q.IsHomogeneous (Module.finrank ℝ V))
    (he : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t q) :
    mixedVolume K = q.coeff (full n) / n.factorial := by
  unfold mixedVolume
  let R := fun p : MvPolynomial (Fin n) ℝ => p.IsHomogeneous (Module.finrank ℝ V) ∧
    ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) = eval t p
  have h : R (Classical.epsilon R) := Classical.epsilon_spec (show ∃ p, R p from ⟨q,hq,he⟩)
  have eq := PolynomialGrid.uniqueness h.1 hq (fun t ht =>
    (h.2 t (fun i => (ht i).le)).symm.trans (he t fun i => (ht i).le))
  exact congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (full n) / n.factorial) eq

private lemma average (hn : Module.finrank ℝ V = n) (K : Fin n → ConvexBody V)
    (W : (Fin n → Fin n) → ℝ)
    (he : ∀ t : Fin n → ℝ, (∀ i, 0 ≤ t i) →
      volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) =
        ∑ f, (∏ j, t (f j)) * W f) :
    mixedVolume K = (∑ e : Equiv.Perm (Fin n), W e) / n.factorial := by
  rw [← extract W]
  apply mixed_coeff
  · rw [hn]
    apply IsHomogeneous.sum
    intro f _
    apply IsHomogeneous.C_mul
    simpa using IsHomogeneous.prod Finset.univ (fun i => X (f i) : Fin n → MvPolynomial (Fin n) ℝ)
      (fun _ => 1) (fun i _ => isHomogeneous_X _ _)
  · intro t ht
    rw [he t ht]
    simp [mul_comm]

private lemma regroup (f : Fin n → Fin m) (W : (Fin n → Fin m) → ℝ) (t : Fin n → ℝ) :
    (∑ g : Fin n → Fin m, (∏ j, ∑ k, if f k = g j then t k else 0) * W g) =
      ∑ h : Fin n → Fin n, (∏ j, t (h j)) * W (f ∘ h) := by
  simp_rw [Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single (f ∘ h)]
  · simp
  · intro g _ hg
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (Ne.symm hi)), zero_mul]
  · simp


-- Repeating bodies along f groups their weights by fibers of f. Extracting
-- the coefficient in the new variables averages the ordered weights over permutations.
private lemma representation (hn : Module.finrank ℝ V = n) (K : Fin m → ConvexBody V) :
    ∃ W : (Fin n → Fin m) → ℝ,
      (∀ t : Fin m → ℝ, (∀ i, 0 ≤ t i) →
        volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) =
          ∑ f, (∏ j, t (f j)) * W f) ∧
      ∀ f : Fin n → Fin m, mixedVolume (K ∘ f) =
        (∑ e : Equiv.Perm (Fin n), W (f ∘ e)) / n.factorial := by
  obtain ⟨P,hP,ev,_⟩ := volume_polynomial (V := V) m
  obtain ⟨W,hW⟩ := ordered (P K) (hn ▸ hP K : (P K).IsHomogeneous n)
  refine ⟨W, fun t ht => (ev K t ht).trans (hW t), fun f => ?_⟩
  apply average hn _ (fun h => W (f ∘ h))
  intro t ht
  let a (i : Fin m) (j : Fin n) : ℝ≥0 := if f j = i then ⟨t j, ht j⟩ else 0
  let s (i : Fin m) := ∑ j, a i j
  have eq : ∑ j, t j • (K ∘ f) j = ∑ i, s i • K i := by
    unfold s
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_eq_single (f j)]
    · simp [a]; rfl
    · intro i _ hi
      simp [a,Ne.symm hi]
    · simp
  have es (i) : (s i : ℝ) = ∑ j, if f j = i then t j else 0 := by
    simp only [s, NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : f j = i <;> simp [a,h]
    rfl
  rw [eq, show volume.real ((∑ i, s i • K i : ConvexBody V) : Set V) =
    eval (fun i => (s i : ℝ)) (P K) from ev K _ (fun i => (s i).coe_nonneg), hW]
  simp_rw [es]
  exact regroup f W t


private lemma perm_mean (n : ℕ) (x : ℝ) :
    (∑ _ : Equiv.Perm (Fin n), x) / n.factorial = x := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem mixedVolume_symmetric {n : ℕ} (hn : Module.finrank ℝ V = n)
    (K : Fin n → ConvexBody V) (e : Equiv.Perm (Fin n)) :
    mixedVolume (K ∘ e) = mixedVolume K := by
  obtain ⟨W,_,h⟩ := representation hn K
  rw [h e, show mixedVolume K = _ from h id]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ (fun _ => rfl)

theorem mixedVolume_expansion {n : ℕ} (hn : Module.finrank ℝ V = n)
    {m : ℕ} (K : Fin m → ConvexBody V) (t : Fin m → ℝ) (ht : ∀ i, 0 ≤ t i) :
    volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) =
      ∑ f : Fin n → Fin m, (∏ j, t (f j)) * mixedVolume (K ∘ f) := by
  obtain ⟨W,ev,h⟩ := representation hn K
  rw [ev t ht]
  simp_rw [h, ← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]
  symm
  refine Eq.trans ?_ (perm_mean n (∑ f, (∏ j, t (f j)) * W f))
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  let E : Equiv.Perm (Fin n → Fin m) :=
    ⟨fun f => f ∘ e, fun f => f ∘ e.symm,
      fun f => by funext i; simp, fun f => by funext i; simp⟩
  apply Fintype.sum_equiv E
  intro f
  exact congrArg (· * W (f ∘ e)) (Equiv.prod_comp e (fun i => t (f i))).symm

theorem mixedVolume_unique {n : ℕ} (hn : Module.finrank ℝ V = n)
    (W : (Fin n → ConvexBody V) → ℝ)
    (hs : ∀ (K : Fin n → ConvexBody V) (e : Equiv.Perm (Fin n)), W (K ∘ e) = W K)
    (h : ∀ m : ℕ, ∀ (K : Fin m → ConvexBody V) (t : Fin m → ℝ), (∀ i, 0 ≤ t i) →
      volume.real ((∑ i, t i • K i : ConvexBody V) : Set V) =
        ∑ f : Fin n → Fin m, (∏ j, t (f j)) * W (K ∘ f)) :
    W = mixedVolume := by
  funext K
  rw [average hn K (fun f => W (K ∘ f)) (h n K)]
  simp_rw [hs, perm_mean]

theorem mixedVolume_diagonal {n : ℕ} (hn : Module.finrank ℝ V = n)
    (K : ConvexBody V) : mixedVolume (fun _ : Fin n => K) = volume.real (K : Set V) := by
  simpa [Function.comp_def] using
    (mixedVolume_expansion hn (fun _ : Fin 1 => K) (fun _ => 1) (fun _ => zero_le_one)).symm

theorem continuous_mixedVolume {n : ℕ} (_hn : Module.finrank ℝ V = n) :
    Continuous (mixedVolume : (Fin n → ConvexBody V) → ℝ) := by
  obtain ⟨P,hP,ev,_,hc,_⟩ := volume_polynomial (V := V) n
  rw [show (mixedVolume : (Fin n → ConvexBody V) → ℝ) =
    (fun K => (P K).coeff (full n) / n.factorial) from
      funext fun K => mixed_coeff K _ (hP K) (ev K)]
  exact (hc _).div_const _

theorem mixedVolume_zero (hn : Module.finrank ℝ V = 0) (K : Fin 0 → ConvexBody V) :
    mixedVolume K = 1 := by
  obtain ⟨P,hP,ev,_,_,hz,_⟩ := volume_polynomial (V := V) 0
  rw [mixed_coeff K _ (hP K) (ev K), hz hn K]
  simp [full]

end A056.Geometry
