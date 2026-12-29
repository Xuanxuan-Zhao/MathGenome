import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegralPointClosure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentData

noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal Topology
namespace A056.IntegralPointClosure

variable {N : ℕ}
private abbrev Pt (N : ℕ) := Current (⊤ : Opens (E N)) 0
private abbrev Test (N : ℕ) := TestForm (⊤ : Opens (E N)) 0

private lemma weights {T : Pt N} (ht : IsIntegerRectifiable T) :
    ∃ w : E N → ℝ, (Function.support w).Countable ∧
      (∀ x, ∃ z : ℤ, w x = z) ∧
      (∀ K : Set (E N), IsCompact K → (K ∩ Function.support w).Finite) ∧
      ∀ α : Test N, HasSum (fun x => w x * α x (fun _ => 0)) (T α) := by
  rcases ht with rfl | ⟨_, w, _, hc, hi, he⟩ | ⟨M, θ, ξ, h, _⟩
  · exact ⟨0, by simp, fun _ => ⟨0, by simp⟩, by simp, by simp⟩
  · simp only [↓reduceIte] at hi
    exact ⟨w,hc,hi.1,fun K hk => hi.2 K hk (Set.subset_univ _),he⟩
  · exact False.elim (by have := h.1; omega)

private lemma measure_weights {T : Pt N} {w : E N → ℝ}
    (hc : (Function.support w).Countable)
    (hi : ∀ x, ∃ z : ℤ, w x = z)
    (hf : ∀ K : Set (E N), IsCompact K → (K ∩ Function.support w).Finite)
    (he : ∀ α : Test N, HasSum (fun x => w x * α x (fun _ => 0)) (T α)) :
    Function.support w ⊆ currentSupport T ∧
      (∑' x, ENNReal.ofReal |w x|) = currentMass T := by
  classical
  let W := fun (i : ℕ) (x : E N) => if i = 0 then w x else 0
  have hW (i) : Function.support (W i) ⊆ (⊤ : Opens (E N)) ∧
      (Function.support (W i)).Countable := by
    refine ⟨Set.subset_univ _,hc.mono ?_⟩
    intro x hx hz
    exact hx (by simp [W,hz])
  have hI (_ : true = true) (i x) : ∃ z : ℤ, W i x = z := by
    by_cases h : i = 0
    · simpa [W,h] using hi x
    · exact ⟨0,by simp [W,h]⟩
  have hl (K : Set (E N)) (hk : IsCompact K) (_ : K ⊆ (⊤ : Opens (E N))) :
      (∑' i, ∑' x : K, ENNReal.ofReal |W i x|) < ⊤ := by
    rw [tsum_eq_sum (s := {0}) (fun i hi => by simp [W,show i ≠ 0 by simpa using hi])]
    simp only [Finset.sum_singleton,W,↓reduceIte]
    have hfin := (hf K hk).preimage (f := (Subtype.val : K → E N)) Subtype.val_injective.injOn
    rw [tsum_eq_sum (s := hfin.toFinset) (fun x hx => by
      have hz : w x = 0 := by by_contra hn; exact hx (hfin.mem_toFinset.mpr ⟨x.property,hn⟩)
      simp [hz])]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  obtain ⟨v,S,hv,_,hs,hμ,hm⟩ := OrientedSuperposition.points W hW hI hl
  have ve : v = w := funext fun x => (hv x).unique (hasSum_ite_eq 0 (w x))
  subst v
  have se : S = T := ContinuousLinearMap.ext fun α => (hs α).1.unique (he α)
  subst S
  have app (A : Set (E N)) (ha : MeasurableSet A) :
      currentMeasure T hμ (Subtype.val ⁻¹' A) =
        ∑' x, ENNReal.ofReal |w x| * Measure.dirac x A := by
    rw [← Measure.map_apply measurable_subtype_coe ha, hm, Measure.sum_apply _ ha]
    simp only [Measure.smul_apply, smul_eq_mul]
  constructor
  · intro x hx
    rw [CurrentMeasure.support T hμ]
    refine ⟨⟨x,Set.mem_univ _⟩,?_,rfl⟩
    rw [Measure.mem_support_iff_forall]
    intro U hu
    have hp := app {x} (measurableSet_singleton x)
    refine lt_of_lt_of_le ?_ (measure_mono (show Subtype.val ⁻¹' {x} ⊆ U from ?_))
    · rw [hp]
      refine lt_of_lt_of_le ?_ (ENNReal.le_tsum x)
      simpa using ENNReal.ofReal_pos.mpr (abs_pos.mpr hx)
    · intro y hy
      have ey : y = ⟨x,Set.mem_univ _⟩ := Subtype.ext hy
      exact ey.symm ▸ mem_of_mem_nhds hu
  · unfold currentMass
    rw [(CurrentMeasure.representation T hμ).2.2,app _ (⊤ : Opens (E N)).isOpen.measurableSet]
    simp

private abbrev Packet (K : Set (E N)) (B : ℕ) :=
  K × Set.Icc (-(B : ℤ)) (B : ℤ)

private def eval {K : Set (E N)} {B : ℕ} (α : Test N) (p : Packet K B) : ℝ :=
  (p.2.val : ℝ) * α p.1.val (fun _ => 0)

private lemma padded {K : Set (E N)} (hk : IsCompact K) (ho : (0 : E N) ∈ K)
    {T : Pt N} (ht : IsIntegerRectifiable T) (hs : currentSupport T ⊆ K)
    {B : ℕ} (hb : currentMass T ≤ ENNReal.ofReal B) :
    ∃ p : Fin B → Packet K B, ∀ α : Test N, T α = ∑ i, eval α (p i) := by
  classical
  obtain ⟨w,hc,hi,hf,he⟩ := weights ht
  obtain ⟨hw,hm⟩ := measure_weights hc hi hf he
  have hk' := hw.trans hs
  have fin : (Function.support w).Finite :=
    (hf K hk).subset (fun x hx => ⟨hk' hx,hx⟩)
  let := fin.fintype
  choose z hz using hi
  have bound := hm.trans_le hb
  have card : Fintype.card (Function.support w) ≤ B := by
    have h : ENNReal.ofReal (Fintype.card (Function.support w)) ≤ ENNReal.ofReal B := by
      apply le_trans _ bound
      apply le_trans _ (ENNReal.tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun x => x ∈ Function.support w)) _)
      rw [tsum_fintype]
      calc
        _ = ∑ _ : Function.support w, (1 : ℝ≥0∞) := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro x _
          have hn : z x ≠ 0 := fun e => x.property (by rw [hz,e];simp)
          have ha : (1 : ℤ) ≤ |z x| := by have := abs_pos.mpr hn; omega
          rw [hz,← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          exact_mod_cast ha
    exact_mod_cast (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  have hbound (x : E N) : z x ∈ Set.Icc (-(B : ℤ)) (B : ℤ) := by
    have h := (ENNReal.le_tsum x).trans bound
    rw [hz, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact abs_le.mp (by exact_mod_cast h)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Function.support w) ≤ Fintype.card (Fin B) by simpa only [Fintype.card_fin] using card)
  let g : Function.support w → Packet K B :=
    fun x => (⟨x,hk' x.property⟩,⟨z x,hbound x⟩)
  let d : Fin B → Packet K B := fun _ => (⟨0,ho⟩,⟨0,by simp⟩)
  refine ⟨Function.extend e g d,fun α => ?_⟩
  have sub : Function.support (fun x => w x * α x (fun _ => 0)) ⊆ Function.support w :=
    fun x hx hn => hx (by simp [hn])
  rw [← (he α).tsum_eq, ← tsum_subtype_eq_of_support_subset sub, tsum_fintype]
  refine Finset.sum_of_injOn e e.injective.injOn (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i _ hn
    rw [Function.extend_apply' g d i (by simpa using hn)]
    simp [eval,d]
  · intro x _
    rw [e.injective.extend_apply,hz]
    rfl

private lemma eval_continuous {K : Set (E N)} {B : ℕ} (α : Test N) :
    Continuous (eval (K := K) (B := B) α) := by
  have h : Continuous (fun z : ℤ => (z : ℝ)) := continuous_of_discreteTopology
  exact (h.comp (continuous_subtype_val.comp continuous_snd)).mul
    ((ContinuousAlternatingMap.apply ℝ (E N) ℝ
      (fun _ : Fin (exteriorArity N 0) => 0)).continuous.comp
        (α.continuous.comp (continuous_subtype_val.comp continuous_fst)))

private lemma combine {K : Set (E N)} {B : ℕ} {T : Pt N} (p : Fin B → Packet K B)
    (he : ∀ α : Test N, T α = ∑ i, eval α (p i)) : IsPointSum true T := by
  classical
  let w := fun x : E N => ∑ i, if x = (p i).1.val then ((p i).2.val : ℝ) else 0
  have hf : (Function.support w).Finite := by
    apply (Set.finite_range fun i => (p i).1.val).subset
    intro x hx
    by_contra hn
    exact hx (Finset.sum_eq_zero fun i _ => ite_eq_right (fun e => hn ⟨i,e.symm⟩))
  refine ⟨rfl,w,Set.subset_univ _,hf.countable,?_,?_⟩
  · simp only [↓reduceIte]
    refine ⟨fun x => ⟨∑ i, if x = (p i).1.val then (p i).2.val else 0,?_⟩,
      fun _ _ _ => hf.subset Set.inter_subset_right⟩
    simp [w]
  intro α
  rw [he]
  simp only [w,Finset.sum_mul]
  apply hasSum_sum
  intro i _
  have hfun : (fun x => (if x = (p i).1.val then ((p i).2.val : ℝ) else 0) *
      α x (fun _ => 0)) = (fun x => if x = (p i).1.val then eval α (p i) else 0) := by
    funext x
    by_cases h : x = (p i).1.val <;> simp [h,eval]
  rw [hfun]
  exact hasSum_ite_eq _ _

private lemma local_mass {m : ℤ} {T : Current (⊤ : Opens (E N)) m}
    (ht : currentMass T < ∞) : HasLocallyFiniteMass T := by
  intro V _ _
  refine lt_of_le_of_lt ?_ ht
  unfold currentMass currentMassOn
  refine iSup_mono fun α => iSup_mono' fun _ => ?_
  exact ⟨Set.subset_univ _,le_rfl⟩

theorem pointClosure (N : ℕ) : ClosureInDegree N 0 := by
  intro S T h
  obtain ⟨hi,⟨K,hk,hs⟩,⟨C,hc,hm⟩,hw,ht,_⟩ := h
  refine ⟨⟨⟨local_mass ht.1,local_mass ht.2⟩,Or.inr (Or.inl ?_),Or.inl
    (currentBoundary_degreeZero T)⟩,ht⟩
  obtain ⟨B,hB⟩ := exists_nat_gt C.toReal
  have bound : C ≤ ENNReal.ofReal B := by
    exact (ENNReal.ofReal_toReal hc.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hB.le)
  let L := insert (0 : E N) K
  have hl : IsCompact L := hk.insert 0
  have repr (j : ℕ) : ∃ p : Fin B → Packet L B, ∀ α : Test N, S j α = ∑ i, eval α (p i) :=
    padded hl (Set.mem_insert _ _) (hi j).1.2.1
      ((hs j).trans (Set.subset_insert _ _)) ((hm j).1.trans bound)
  choose p hp using repr
  let : CompactSpace L := isCompact_iff_compactSpace.mp hl
  let : CompactSpace (Set.Icc (-(B : ℤ)) (B : ℤ)) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨q,φ,hφ,hq⟩ := CompactSpace.tendsto_subseq p
  apply combine q
  intro α
  apply tendsto_nhds_unique ((hw α).comp hφ.tendsto_atTop)
  simp only [Function.comp_def,hp]
  apply tendsto_finsetSum
  intro i _
  exact (eval_continuous α).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hq i)

end A056.IntegralPointClosure
