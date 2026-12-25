import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Strata
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UnarySmooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SmoothPieces
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace JointGeometry.GEO13

open Set Filter
open scoped Topology
open Specs.JointGeometry.GEO13_SmoothPieces
open Specs.JointGeometry.GEO13_RCF (coordinateTopology)

universe v w

noncomputable section

variable {E : Expansion.{0,v,w} ℝ} {n : ℕ}

open private dCongr dPull dAnd dNot dImp dLt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dExists dForall dIoo' dMember from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval
open private slopeBound dSlopeBound dPos derivativeFormula derivativeFormula_iff
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UnarySmooth

private abbrev Pred {ι : Type*} (E : Expansion.{0,v,w} ℝ) (P : (ι → ℝ) → Prop) :=
  Definable E {z | P z}

private abbrev ScalarGraph (E : Expansion.{0,v,w} ℝ) (U : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :=
  Pred E (fun z : Fin n ⊕ Fin 1 → ℝ => z ∘ Sum.inl ∈ U ∧ f (z ∘ Sum.inl) = z (Sum.inr 0))

private theorem scalarGraph_iff {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} :
    ScalarGraph E U f ↔ DefinableScalarMap E (fun x : U => f x) := by
  have he (z : Fin n ⊕ Fin 1 → ℝ) :
      (z ∘ Sum.inl ∈ U ∧ f (z ∘ Sum.inl) = z (Sum.inr 0)) ↔
        ∃ x : U, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = fun _ : Fin 1 => f x := by
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨⟨_, hz⟩, rfl, funext fun j => by fin_cases j; exact h.symm⟩
    · rintro ⟨x, hx, hv⟩
      rw [hx]
      exact ⟨x.property, (congrFun hv 0).symm⟩
  exact ⟨fun h => dCongr h (fun z => (he z).symm), fun h => dCongr h he⟩

private abbrev line (x : Fin n → ℝ) (i : Fin n) : ℝ → Fin n → ℝ :=
  Function.update x i

private theorem continuous_line (x : Fin n → ℝ) (i : Fin n) : Continuous (line x i) :=
  continuous_pi fun j => by
    by_cases h : j = i
    · subst j
      change Continuous (fun t : ℝ => Function.update x i t i)
      simp only [Function.update_self]
      exact continuous_id
    · simpa [line, Function.update_of_ne h] using
        (continuous_const : Continuous (fun _ : ℝ => x j))

private theorem dScalarGraphAt {ι : Type*} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : ScalarGraph E U f) (a : Fin n → ι) (b : ι) :
    Pred E (fun z => z ∘ a ∈ U ∧ f (z ∘ a) = z b) :=
  dPull hf (Sum.elim a (fun _ => b))

private theorem dSlopeOnLine {ι : Type*} {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : ScalarGraph E U f) (a : Fin n → ι) (i : Fin n) (y m c : ι) :
    Pred E (fun z => z ∘ a ∈ U ∧ line (z ∘ a) i (z y) ∈ U ∧
      slopeBound (z (a i)) (z y) (f (z ∘ a)) (f (line (z ∘ a) i (z y))) (z m) (z c)) := by
  let j : ι → (ι ⊕ Fin 1) ⊕ Fin 1 := fun j => Sum.inl (Sum.inl j)
  have h := dAnd (dScalarGraphAt hf (j ∘ a) (Sum.inl (Sum.inr 0)))
    (dAnd (dScalarGraphAt hf (j ∘ Function.update a i y) (Sum.inr 0))
      (dSlopeBound (j (a i)) (j y) (Sum.inl (Sum.inr 0)) (Sum.inr 0) (j m) (j c)))
  apply dCongr (dExists (P := fun z A => ∃ B, ((z ∘ a ∈ U ∧ f (z ∘ a) = A) ∧
      (z ∘ Function.update a i y ∈ U ∧ f (z ∘ Function.update a i y) = B) ∧
      slopeBound (z (a i)) (z y) A B (z m) (z c)))
    (dExists (P := fun z B => (((z ∘ Sum.inl) ∘ a ∈ U ∧
      f ((z ∘ Sum.inl) ∘ a) = z (Sum.inr 0)) ∧
      ((z ∘ Sum.inl) ∘ Function.update a i y ∈ U ∧
      f ((z ∘ Sum.inl) ∘ Function.update a i y) = B) ∧
      slopeBound (z (Sum.inl (a i))) (z (Sum.inl y)) (z (Sum.inr 0)) B
        (z (Sum.inl m)) (z (Sum.inl c)))) h))
  intro z
  symm
  have hl : z ∘ Function.update a i y = line (z ∘ a) i (z y) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [line]
    · simp [line, Function.update_of_ne hk]
  change (∃ A B : ℝ, ((z ∘ a ∈ U ∧ f (z ∘ a) = A) ∧
    (z ∘ Function.update a i y ∈ U ∧ f (z ∘ Function.update a i y) = B) ∧
    slopeBound (z (a i)) (z y) A B (z m) (z c))) ↔ _
  rw [hl]
  exact ⟨fun ⟨_, _, ⟨hx, rfl⟩, ⟨hy, rfl⟩, hs⟩ => ⟨hx, hy, hs⟩,
    fun ⟨hx, hy, hs⟩ => ⟨_, _, ⟨hx, rfl⟩, ⟨hy, rfl⟩, hs⟩⟩

private theorem dCoordinateDerivative {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : ScalarGraph E U f) (i : Fin n) :
    Pred E (fun z : Fin n ⊕ Fin 1 → ℝ =>
      derivativeFormula (line (z ∘ Sum.inl) i ⁻¹' U) (f ∘ line (z ∘ Sum.inl) i)
        (z (Sum.inl i)) (z (Sum.inr 0))) := by
  unfold derivativeFormula
  apply dForall
  apply dImp (dPos (Sum.inr 0))
  apply dExists
  apply dAnd (dLt (Sum.inr 0) (Sum.inl (Sum.inl (Sum.inl i))))
  apply dExists
  apply dAnd (dLt (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) (Sum.inr 0))
  apply dForall
  apply dImp (dAnd (dLt (Sum.inl (Sum.inl (Sum.inr 0))) (Sum.inr 0))
    (dLt (Sum.inr 0) (Sum.inl (Sum.inr 0))))
  apply dCongr (dSlopeOnLine hf (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))))
    i (Sum.inr 0) (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))))
    (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))))
  intro z
  simp [line, Function.comp_def]

private abbrev partialValue (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :=
  deriv (f ∘ line x i) (x i)

private theorem coordinateDerivative_iff {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} {i : Fin n} {x : Fin n → ℝ} {m : ℝ} :
    derivativeFormula (line x i ⁻¹' U) (f ∘ line x i) (x i) m ↔
      x ∈ U ∧ HasDerivAt (f ∘ line x i) m (x i) := by
  rw [derivativeFormula_iff, (hU.preimage (continuous_line x i)).interior_eq]
  simp [line]

private theorem dCoordinateDifferentiable {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hf : ScalarGraph E U f) (i : Fin n) :
    Pred E (fun x => x ∈ U ∧ DifferentiableAt ℝ (f ∘ line x i) (x i)) := by
  apply dCongr (dExists (P := fun x m =>
    derivativeFormula (line x i ⁻¹' U) (f ∘ line x i) (x i) m)
    (dCoordinateDerivative hf i))
  intro x
  symm
  change (∃ m, derivativeFormula (line x i ⁻¹' U) (f ∘ line x i) (x i) m) ↔ _
  simp only [coordinateDerivative_iff hU]
  exact ⟨fun ⟨_, hx, hm⟩ => ⟨hx, hm.differentiableAt⟩,
    fun ⟨hx, hm⟩ => ⟨_, hx, hm.hasDerivAt⟩⟩

private theorem dPartialValue {U V : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → ℝ} (hf : ScalarGraph E U f) (i : Fin n)
    (hV : Definable E V)
    (h : ∀ x ∈ V, x ∈ U ∧ DifferentiableAt ℝ (f ∘ line x i) (x i)) :
    ScalarGraph E V (partialValue f i) := by
  apply dCongr (dAnd (dPull (P := fun x => x ∈ V) hV Sum.inl) (dCoordinateDerivative hf i))
  intro z
  symm
  change (_ ∧ derivativeFormula (line (z ∘ Sum.inl) i ⁻¹' U) _ ((z ∘ Sum.inl) i) _) ↔ _
  rw [coordinateDerivative_iff hU (x := z ∘ Sum.inl) (i := i) (f := f)]
  exact ⟨fun ⟨hz, _, hm⟩ => ⟨hz, hm.deriv⟩,
    fun ⟨hz, hm⟩ => ⟨hz, (h _ hz).1, hm ▸ (h _ hz).2.hasDerivAt⟩⟩


open private dEx dFiniteAll dSingleton from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private definable_cell_carrier compatible_cell_subset from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep

private theorem realOrderTopology :
    (inferInstance : TopologicalSpace ℝ) = Preorder.topology ℝ :=
  OrderTopology.topology_eq_generate_intervals

private theorem realCoordinateTopology {ι : Type*} :
    (inferInstance : TopologicalSpace (ι → ℝ)) =
      @Pi.topologicalSpace ι (fun _ => ℝ) (fun _ => Preorder.topology ℝ) :=
  congrArg (@Pi.topologicalSpace ι (fun _ => ℝ)) (funext fun _ => realOrderTopology)

private theorem dRealClosure {S : Set (Fin n → ℝ)} (hS : Definable E S) :
    Definable E (closure S) := by
  rw [show @closure _ inferInstance S = @closure _ (coordinateTopology ℝ n) S from
    congrArg (fun t => @closure _ t S) realCoordinateTopology]
  exact definable_closure hS

private theorem dFixedLine {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : ScalarGraph E U f) (x : Fin n → ℝ) (i : Fin n) {l r : ℝ}
    (h : Ioo l r ⊆ line x i ⁻¹' U) :
    Pred E (fun z : Fin 2 → ℝ => z 0 ∈ Ioo l r ∧ (f ∘ line x i) (z 0) = z 1) := by
  let a : Fin n → Fin 2 ⊕ Fin n := Function.update Sum.inr i (Sum.inl 0)
  have hfix := dFiniteAll fun j : Fin n =>
    dPull (dSingleton E (x j)) (fun _ => Sum.inr (α := Fin 2) j)
  have hg := dEx (dAnd (dScalarGraphAt hf a (Sum.inl 1)) hfix)
  apply dCongr (dAnd (dMember (dIoo' E l r) (0 : Fin 2)) hg)
  intro z
  symm
  change (_ ∧ ∃ y : Fin n → ℝ, ((Sum.elim z y ∘ a ∈ U) ∧
    f (Sum.elim z y ∘ a) = z 1) ∧ (∀ j, y j = x j)) ↔ _
  have ha : Sum.elim z x ∘ a = line x i (z 0) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [a, line]
    · simp [a, line, Function.update_of_ne hj]
  constructor
  · rintro ⟨hz, y, ⟨_, hy⟩, he⟩
    rw [funext he, ha] at hy
    exact ⟨hz, hy⟩
  · rintro ⟨hz, hy⟩
    exact ⟨hz, x, ⟨by rw [ha]; exact h hz, by rw [ha]; exact hy⟩, fun _ => rfl⟩

private theorem badPartial_interior_empty (ho : IsOMinimal E)
    {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : ScalarGraph E U f) (i : Fin n) :
    interior {x ∈ U | ¬ DifferentiableAt ℝ (f ∘ line x i) (x i)} = ∅ := by
  let W := interior {x ∈ U | ¬ DifferentiableAt ℝ (f ∘ line x i) (x i)}
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : x i ∈ line x i ⁻¹' W := by simpa [line] using hx
  have hW : IsOpen (line x i ⁻¹' W) := isOpen_interior.preimage (continuous_line x i)
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hW.mem_nhds hx')
  have hU : Ioo l r ⊆ line x i ⁻¹' U := fun t ht => (interior_subset (hsub ht)).1
  obtain ⟨cuts, _, hopen, hsmooth, _⟩ :=
    unary_smooth E ho ordConnected_Ioo (dFixedLine hf x i hU)
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ Ioo l r, t ∉ (cuts : Set ℝ) := by
    by_contra! h
    exact Ioo_infinite (hl.trans hr) (cuts.finite_toSet.subset h)
  have hd := (hsmooth.differentiableOn (by norm_num) t ⟨ht, ht'⟩).differentiableAt
    (hopen.mem_nhds ⟨ht, ht'⟩)
  have he : line (line x i t) i = line x i := by
    funext s j
    by_cases hj : j = i
    · subst j
      simp [line]
    · simp [line, Function.update_of_ne hj]
  have hb := (interior_subset (hsub ht)).2
  rw [he, show line x i t i = t by simp [line]] at hb
  exact hb hd

private theorem realDimension_lt_of_empty_interior (ho : IsOMinimal E)
    {S : Set (Fin n → ℝ)} (hS : Definable E S) (hi : interior S = ∅) :
    intrinsicDimension E S < (n : WithBot ℕ) := by
  apply lt_of_le_of_ne (intrinsic_dimension_le_ambient E ho S)
  intro h
  have hn := (intrinsic_dimension_full_iff_interior E ho hS).1 h
  change (@interior _ (coordinateTopology ℝ n) S).Nonempty at hn
  rw [← show (inferInstance : TopologicalSpace (Fin n → ℝ)) =
    coordinateTopology ℝ n from realCoordinateTopology, hi] at hn
  exact not_nonempty_empty hn

private theorem closure_has_empty_interior (ho : IsOMinimal E)
    {S : Set (Fin n → ℝ)} (hS : Definable E S) (hi : interior S = ∅) :
    interior (closure S) = ∅ := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  have hd := (closure_dimension E ho hS hne).2
  change intrinsicDimension E (@closure _ (coordinateTopology ℝ n) S) = _ at hd
  rw [← show (inferInstance : TopologicalSpace (Fin n → ℝ)) =
    coordinateTopology ℝ n from realCoordinateTopology] at hd
  have hlt := hd.trans_lt (realDimension_lt_of_empty_interior ho hS hi)
  by_contra! hn
  apply hlt.ne
  apply (intrinsic_dimension_full_iff_interior E ho (dRealClosure hS)).2
  change (@interior _ (coordinateTopology ℝ n) (closure S)).Nonempty
  rw [← show (inferInstance : TopologicalSpace (Fin n → ℝ)) =
    coordinateTopology ℝ n from realCoordinateTopology]
  exact hn

private theorem denseOpen_inter {X : Type*} [TopologicalSpace X]
    {U V W : Set X} (hV : IsOpen V)
    (hVU : V ⊆ U) (hDV : U ⊆ closure V) (hDW : U ⊆ closure W) :
    U ⊆ closure (V ∩ W) := by
  intro x hx
  rw [mem_closure_iff]
  intro N hN hxN
  obtain ⟨y, hyN, hyV⟩ := mem_closure_iff.mp (hDV hx) N hN hxN
  obtain ⟨z, ⟨hzN, hzV⟩, hzW⟩ :=
    mem_closure_iff.mp (hDW (hVU hyV)) (N ∩ V) (hN.inter hV) ⟨hyN, hyV⟩
  exact ⟨z, hzN, hzV, hzW⟩

private theorem denseOpen_iInter {ι : Type*} [Finite ι]
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hdef : Definable E U)
    {V : ι → Set (Fin n → ℝ)}
    (hsub : ∀ i, V i ⊆ U) (hopen : ∀ i, IsOpen (V i))
    (hV : ∀ i, Definable E (V i)) (hdense : ∀ i, U ⊆ closure (V i)) :
    ∃ W : Set (Fin n → ℝ), W ⊆ U ∧ IsOpen W ∧ Definable E W ∧
      U ⊆ closure W ∧ ∀ i, W ⊆ V i := by
  classical
  let := Fintype.ofFinite ι
  let W := U ∩ ⋂ i, V i
  refine ⟨W, inter_subset_left, hU.inter (isOpen_iInter_of_finite hopen),
    dAnd hdef (dCongr (dFiniteAll (P := fun i x => x ∈ V i) hV)
      (fun _ => mem_iInter)), ?_, fun i => inter_subset_right.trans (iInter_subset _ i)⟩
  have aux (s : Finset ι) : U ⊆ closure (U ∩ ⋂ i ∈ s, V i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (subset_closure : U ⊆ closure U)
    | insert i s hi ih =>
      rw [Finset.set_biInter_insert, ← inter_left_comm]
      exact denseOpen_inter (hopen i) (hsub i) (hdense i) ih
  simpa [W] using aux Finset.univ

private theorem dense_coordinate_differentiability (ho : IsOMinimal E)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hdef : Definable E U)
    {k : ℕ} {f : Fin k → (Fin n → ℝ) → ℝ} (hf : ∀ j, ScalarGraph E U (f j)) :
    ∃ V : Set (Fin n → ℝ), V ⊆ U ∧ IsOpen V ∧ Definable E V ∧ U ⊆ closure V ∧
      ∀ j i x, x ∈ V → DifferentiableAt ℝ (f j ∘ line x i) (x i) := by
  let B (q : Fin k × Fin n) := {x ∈ U | ¬ DifferentiableAt ℝ (f q.1 ∘ line x q.2) (x q.2)}
  let V (q : Fin k × Fin n) := U \ closure (B q)
  have hd (q : Fin k × Fin n) : Definable E (B q) := by
    apply dCongr (dAnd hdef (dNot (dCoordinateDifferentiable hU (hf q.1) q.2)))
    intro x
    simp
    tauto
  have hi (q : Fin k × Fin n) :
      interior (closure (B q)) = ∅ :=
    closure_has_empty_interior ho (hd q) (badPartial_interior_empty ho (hf q.1) q.2)
  have hvd (q : Fin k × Fin n) : U ⊆ closure (V q) := by
    intro x hx
    rw [mem_closure_iff]
    intro N hN hxN
    have hne : ¬ N ∩ U ⊆ closure (B q) := by
      intro h
      have := interior_maximal h (hN.inter hU) (show x ∈ N ∩ U from ⟨hxN, hx⟩)
      rw [hi] at this
      exact this
    obtain ⟨y, hy, hbad⟩ := not_subset.mp hne
    exact ⟨y, hy.1, hy.2, hbad⟩
  obtain ⟨W, hsub, hWo, hWd, hWc, hW⟩ := denseOpen_iInter hU hdef
    (V := V) (fun _ => sdiff_subset) (fun _ => hU.sdiff isClosed_closure)
    (fun q => dAnd hdef (dNot (dRealClosure (hd q)))) hvd
  refine ⟨W, hsub, hWo, hWd, hWc, fun j i x hx => ?_⟩
  by_contra hn
  exact (hW (j,i) hx).2 (subset_closure ⟨hsub hx, hn⟩)


private theorem dense_continuous_open (ho : IsOMinimal E)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hdef : Definable E U)
    {k : ℕ} {f : Fin k → (Fin n → ℝ) → ℝ}
    (hf : ∀ j, DefinableScalarMap E (fun x : U => f j x)) :
    ∃ V : Set (Fin n → ℝ), V ⊆ U ∧ IsOpen V ∧ Definable E V ∧ U ⊆ closure V ∧
      ∀ j, ContinuousOn (f j) V := by
  classical
  obtain ⟨D, hD, hc, hfD⟩ := piecewise_continuity E ho n {U} (finite_singleton U)
    (fun S hS => (mem_singleton_iff.mp hS).symm ▸ hdef)
    k (fun _ => U) (fun j x => f j x) (fun _ => hdef) hf
  let I := {c : D.1 // c.val.dimension = n ∧ c.val.carrier ⊆ U}
  have : Finite D.1 := (decompositionFinite D).to_subtype
  let V := ⋃ c : I, c.val.val.carrier
  have hOpen (c : I) : IsOpen c.val.val.carrier := by
    have h := (cell_interior D c.val).2.1 c.property.1
    exact (congrArg (fun τ => @IsOpen _ τ c.val.val.carrier) realCoordinateTopology).mpr h
  have hDense : Dense {x | ∃ c : D.1, c.val.dimension = n ∧ x ∈ c.val.carrier} :=
    (congrArg (fun τ => @Dense _ τ _) realCoordinateTopology).mpr (full_cells_dense D)
  refine ⟨V, iUnion_subset (fun c => c.property.2), isOpen_iUnion hOpen, ?_, ?_, ?_⟩
  · letI := E.interpretation
    exact Set.definable_iUnion_of_finite fun c : I => definable_cell_carrier hD c.val
  · intro x hx
    rw [mem_closure_iff]
    intro N hN hxN
    obtain ⟨y, ⟨hyN, hyU⟩, c, hdim, hy⟩ :=
      hDense.inter_open_nonempty (N ∩ U) (hN.inter hU) ⟨x, hxN, hx⟩
    have hs := compatible_cell_subset hc (Or.inl (mem_singleton U)) c hy hyU
    exact ⟨y, hyN, mem_iUnion.mpr ⟨⟨c, hdim, hs⟩, hy⟩⟩
  · intro j x hx
    obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
    let y : U := ⟨x, c.property.2 hxc⟩
    have h := hfD j c.val.val c.val.property
    have ht : (inferInstance : TopologicalSpace U) =
        TopologicalSpace.induced Subtype.val (coordinateTopology ℝ n) :=
      congrArg (TopologicalSpace.induced Subtype.val) realCoordinateTopology
    have h' := (congrArg₂ (fun τ σ => @ContinuousOn U ℝ τ σ
      (fun z : U => f j z) (Subtype.val ⁻¹' c.val.val.carrier)) ht realOrderTopology).mpr h
    have hat : ContinuousAt (f j) x := hU.isOpenEmbedding_subtypeVal.continuousAt_iff.mp
      ((h' y hxc).continuousAt (((hOpen c).preimage continuous_subtype_val).mem_nhds hxc))
    exact hat.continuousWithinAt

private def coordinateLinear (m : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, m i • ContinuousLinearMap.proj i

private theorem coordinateLinear_apply (m x : Fin n → ℝ) :
    coordinateLinear m x = ∑ i, m i * x i := by
  simp [coordinateLinear]

private theorem line_derivative {U : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    {i : Fin n} {x : Fin n → ℝ} {t : ℝ}
    (h : ∀ y ∈ U, DifferentiableAt ℝ (f ∘ line y i) (y i)) (ht : line x i t ∈ U) :
    HasDerivAt (f ∘ line x i) (partialValue f i (line x i t)) t := by
  have he : line (line x i t) i = line x i := by
    funext s j
    by_cases hj : j = i
    · subst j
      simp [line]
    · simp [line, Function.update_of_ne hj]
  have hval : line x i t i = t := Function.update_self i t x
  unfold partialValue
  rw [he, hval]
  have hd := (h _ ht).hasDerivAt
  rwa [he, hval] at hd

open private isLittleO_sub_sub_fderiv from Mathlib.Analysis.Calculus.FDeriv.Partial

open Asymptotics in
private theorem hasFDerivAt_of_continuous_coordinates
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) {f : (Fin n → ℝ) → ℝ}
    (hd : ∀ i y, y ∈ U → DifferentiableAt ℝ (f ∘ line y i) (y i))
    {x : Fin n → ℝ} (hx : x ∈ U) (hc : ∀ i, ContinuousAt (partialValue f i) x) :
    HasFDerivAt f (coordinateLinear (fun i => partialValue f i x)) x := by
  classical
  let q (s : Finset (Fin n)) (y : Fin n → ℝ) (i : Fin n) := if i ∈ s then y i else x i
  have qt (s : Finset (Fin n)) : Tendsto (q s) (𝓝 x) (𝓝 x) := by
    have hq : Continuous (q s) := continuous_pi fun i => by
      by_cases hi : i ∈ s
      · simpa [q, hi] using (continuous_apply i : Continuous fun y : Fin n → ℝ => y i)
      · simpa [q, hi] using (continuous_const : Continuous fun _ : Fin n → ℝ => x i)
    simpa [q] using (hq.continuousAt (x := x)).tendsto
  have inc (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
      (fun y => f (q (insert i s) y) - f (q s y) - partialValue f i x * (y i - x i))
        =o[𝓝 x] (fun y => y - x) := by
    let L (a : ℝ) : ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.id ℝ ℝ
    let g (y : Fin n → ℝ) (t : ℝ) := f (line (q s y) i t)
    let D (y : Fin n → ℝ) (t : ℝ) := L (partialValue f i (line (q s y) i t))
    have ht : Tendsto (fun z : (Fin n → ℝ) × ℝ => line (q s z.1) i z.2)
        (𝓝 x ×ˢ 𝓝 (x i)) (𝓝 x) := by
      rw [← nhds_prod_eq]
      apply tendsto_pi_nhds.mpr
      intro j
      by_cases hj : j = i
      · subst j
        simpa [line] using (continuous_snd.continuousAt (x := (x, x i))).tendsto
      · simpa [line, Function.update_of_ne hj, Function.comp_def] using
          ((continuous_apply j).continuousAt.tendsto.comp
            ((qt s).comp (continuous_fst.continuousAt (x := (x, x i)))))
    have hD : ∀ᶠ z in 𝓝 x ×ˢ 𝓝 (x i),
        HasFDerivWithinAt (g z.1) (D z.1 z.2) univ z.2 := by
      filter_upwards [ht.eventually (hU.mem_nhds hx)] with z hz
      have h := (line_derivative (hd i) hz).hasFDerivAt.hasFDerivWithinAt (s := univ)
      have hEq : D z.1 z.2 =
          ContinuousLinearMap.toSpanSingleton ℝ (partialValue f i (line (q s z.1) i z.2)) := by
        ext
        simp [L, D, mul_comm]
      rw [hEq]
      exact h
    have hDc : Tendsto (↿D) (𝓝 x ×ˢ 𝓝 (x i))
        (𝓝 (L (partialValue f i x))) :=
      ((continuous_id.smul continuous_const : Continuous L).continuousAt.tendsto.comp
        ((hc i).tendsto.comp ht))
    have h := isLittleO_sub_sub_fderiv (f := g) (f' := D)
      ((continuous_apply i).continuousAt (x := x))
      (tendsto_const_nhds (x := x i)) univ (by simp) (by simpa only [nhdsWithin_univ] using hD)
      (by simpa only [nhdsWithin_univ] using hDc)
    have h₁ (y : Fin n → ℝ) : line (q s y) i (y i) = q (insert i s) y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [line, q]
      · simp [line, q, hj]
    have h₂ (y : Fin n → ℝ) : line (q s y) i (x i) = q s y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [line, q, hi]
      · simp [line, Function.update_of_ne hj]
    simp only [g, L, h₁, h₂, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] at h
    exact h.trans_isBigO (isBigO_of_le _ fun y => norm_le_pi_norm (y - x) i)
  have aux (s : Finset (Fin n)) :
      (fun y => f (q s y) - f x - ∑ i ∈ s, partialValue f i x * (y i - x i))
        =o[𝓝 x] (fun y => y - x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp [q]
    | insert i s hi ih =>
      convert (inc s i hi).add ih using 1
      funext y
      rw [Finset.sum_insert hi]
      ring
  apply hasFDerivAt_iff_isLittleO.mpr
  simpa [coordinateLinear_apply, q] using aux Finset.univ

private theorem dense_smooth_open_aux (ho : IsOMinimal E) (p : ℕ) :
    ∀ {k : ℕ} {U : Set (Fin n → ℝ)} (f : Fin k → (Fin n → ℝ) → ℝ),
    IsOpen U → Definable E U → (∀ j, ScalarGraph E U (f j)) →
      ∃ V : Set (Fin n → ℝ), V ⊆ U ∧ IsOpen V ∧ Definable E V ∧
        U ⊆ closure V ∧ ∀ j, ContDiffOn ℝ (p : ℕ) (f j) V := by
  induction p with
  | zero =>
    intro k U f hU hdef hf
    obtain ⟨V, hsub, hVo, hVd, hVc, hV⟩ :=
      dense_continuous_open ho hU hdef (fun j => scalarGraph_iff.mp (hf j))
    exact ⟨V, hsub, hVo, hVd, hVc, fun j => contDiffOn_zero.mpr (hV j)⟩
  | succ p ih =>
    intro k U f hU hdef hf
    obtain ⟨D, hDsub, hDo, hDd, hDc, hD⟩ := dense_coordinate_differentiability ho hU hdef hf
    let g (j : Fin (k * n)) :=
      partialValue (f (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2
    have hg (j : Fin (k * n)) : ScalarGraph E D (g j) :=
      dPartialValue hU (hf _) _ hDd (fun x hx => ⟨hDsub hx, hD _ _ x hx⟩)
    obtain ⟨V, hVsub, hVo, hVd, hVc, hV⟩ := ih g hDo hDd hg
    have hp (j : Fin k) (i : Fin n) : ContDiffOn ℝ (p : ℕ) (partialValue (f j) i) V := by
      simpa only [g, Equiv.symm_apply_apply] using hV (finProdFinEquiv (j,i))
    have hDer (j : Fin k) (x : Fin n → ℝ) (hx : x ∈ V) :=
      hasFDerivAt_of_continuous_coordinates hVo (fun i y hy => hD j i y (hVsub hy)) hx
        (fun i => ((hp j i).continuousOn x hx).continuousAt (hVo.mem_nhds hx))
    refine ⟨V, hVsub.trans hDsub, hVo, hVd, hDc.trans (closure_minimal hVc isClosed_closure), ?_⟩
    intro j
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hVo]
    refine ⟨fun x hx => (hDer j x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply ContDiffOn.congr ?_ (fun x hx => (hDer j x hx).fderiv)
    exact ContDiffOn.sum fun i _ => (hp j i).smul_const (ContinuousLinearMap.proj i)

theorem dense_smooth_open : denseSmoothOpenStatement.{v,w} := by
  intro E ho n k p U f _ hU hdef hf
  exact dense_smooth_open_aux ho p f hU hdef (fun j => scalarGraph_iff.mpr (hf j))


open Specs.JointGeometry.GEO13_Cylinders (CylindricalLevels)

private abbrev Coords (n : ℕ) := Fin n → ℝ

private def sectionIndices {d k n : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) :
    Fin d ⊕ Fin (k + 1) ≃ Fin (n + 1) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
    ((Equiv.sumAssoc (Fin d) (Fin k) (Fin 1)).symm.trans
      ((Equiv.sumCongr σ (Equiv.refl _)).trans finSumFinEquiv))

private def bandIndices {d k n : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) :
    Fin (d + 1) ⊕ Fin k ≃ Fin (n + 1) :=
  (Equiv.sumComm _ _).trans (sectionIndices ((Equiv.sumComm _ _).trans σ))

private abbrev freeCoords {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) (z : Coords n) :
    Coords d := fun j => z (σ (.inl j))

private abbrev graphCoords {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) (z : Coords n) :
    Coords k := fun j => z (σ (.inr j))

private theorem free_section {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) (z : Coords (n + 1)) :
    freeCoords (sectionIndices σ) z = freeCoords σ (Fin.init z) := rfl

private theorem graph_section {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) (z : Coords (n + 1)) :
    graphCoords (sectionIndices σ) z = Fin.snoc (graphCoords σ (Fin.init z)) (z (Fin.last n)) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [graphCoords, sectionIndices, finSumFinEquiv_apply_right]
    rfl
  · simp [graphCoords, sectionIndices, Fin.init, finSumFinEquiv_apply_left]
    rfl

private theorem free_band {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) (z : Coords (n + 1)) :
    freeCoords (bandIndices σ) z = Fin.snoc (freeCoords σ (Fin.init z)) (z (Fin.last n)) :=
  graph_section ((Equiv.sumComm _ _).trans σ) z

private theorem graph_band {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) (z : Coords (n + 1)) :
    graphCoords (bandIndices σ) z = graphCoords σ (Fin.init z) :=
  free_section ((Equiv.sumComm _ _).trans σ) z

private abbrev GraphChart {d k : ℕ} (S : Set (Coords n)) (σ : Fin d ⊕ Fin k ≃ Fin n)
    (U : Set (Coords d)) (f : Coords d → Coords k) :=
  ∀ z, z ∈ S ↔ freeCoords σ z ∈ U ∧ graphCoords σ z = f (freeCoords σ z)

private def assemble {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) (a : Coords d) (b : Coords k) :
    Coords n := Sum.elim a b ∘ σ.symm

@[simp] private theorem assemble_free {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n)
    (a : Coords d) (b : Coords k) : freeCoords σ (assemble σ a b) = a := by
  funext i
  simp [assemble]

@[simp] private theorem assemble_graph {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n)
    (a : Coords d) (b : Coords k) : graphCoords σ (assemble σ a b) = b := by
  funext i
  simp [assemble]

private theorem assemble_inverse {d k : ℕ} (σ : Fin d ⊕ Fin k ≃ Fin n) (z : Coords n) :
    assemble σ (freeCoords σ z) (graphCoords σ z) = z := by
  funext i
  obtain ⟨j, rfl⟩ := σ.surjective i
  cases j <;> simp [assemble]

private theorem chart_cut {d k : ℕ} {base : Cell ℝ n}
    {σ : Fin d ⊕ Fin k ≃ Fin n} {U : Set (Coords d)} {f : Coords d → Coords k}
    (hf : ContinuousOn f U) (hg : GraphChart base.carrier σ U f)
    (s : Stack base) (j : Fin s.count) :
    ∃ g : Coords d → ℝ, ContinuousOn g U ∧
      ∀ a (ha : a ∈ U), g a = s.cut j
        ⟨assemble σ a (f a), (hg _).2 (by simpa using ha)⟩ := by
  classical
  let b (a : U) : base.carrier :=
    ⟨assemble σ a (f a), (hg _).2 (by simp [a.property])⟩
  have hb : Continuous b := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun a : U => Sum.elim a.val (f a) (σ.symm i))
    cases h : σ.symm i with
    | inl j => exact (continuous_apply j).comp continuous_subtype_val
    | inr j => exact (continuous_apply j).comp (continuousOn_iff_continuous_domRestrict.mp hf)
  have hcut : Continuous (s.cut j) := by
    have ht : (inferInstance : TopologicalSpace base.carrier) =
        TopologicalSpace.induced Subtype.val (coordinateTopology ℝ n) :=
      congrArg (TopologicalSpace.induced Subtype.val) realCoordinateTopology
    exact (congrArg₂ (fun τ η => @Continuous base.carrier ℝ τ η (s.cut j))
      ht realOrderTopology).mpr (s.continuous_cut j)
  let g (a : Coords d) := if h : a ∈ U then s.cut j (b ⟨a,h⟩) else 0
  refine ⟨g, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · simpa [g, Set.domRestrict, Function.comp_def] using hcut.comp hb
  · intro a ha
    simp [g, ha, b]

private theorem chart_cut_eq {d k : ℕ} {base : Cell ℝ n}
    {σ : Fin d ⊕ Fin k ≃ Fin n} {U : Set (Coords d)} {f : Coords d → Coords k}
    (hg : GraphChart base.carrier σ U f) {s : Stack base} {j : Fin s.count}
    {g : Coords d → ℝ}
    (he : ∀ a (ha : a ∈ U), g a = s.cut j
      ⟨assemble σ a (f a), (hg _).2 (by simpa using ha)⟩)
    (z : base.carrier) : g (freeCoords σ z.val) = s.cut j z := by
  obtain ⟨ha, hf⟩ := (hg z.val).mp z.property
  rw [he _ ha]
  congr 1
  apply Subtype.ext
  change assemble σ (freeCoords σ z.val) (f (freeCoords σ z.val)) = z.val
  rw [← hf, assemble_inverse]

private theorem open_band_domain {d k : ℕ} {U : Set (Coords d)} (hU : IsOpen U)
    {g : Fin k → Coords d → ℝ} (hg : ∀ j, ContinuousOn (g j) U) (b : Fin (k + 1)) :
    IsOpen {a : Coords (d + 1) | Fin.init a ∈ U ∧
      (∀ j : Fin k, j.val < b.val → g j (Fin.init a) < a (Fin.last d)) ∧
      (∀ j : Fin k, b.val ≤ j.val → a (Fin.last d) < g j (Fin.init a))} := by
  let R := (Fin.init : Coords (d + 1) → Coords d) ⁻¹' U
  have hi : Continuous (Fin.init : Coords (d + 1) → Coords d) :=
    continuous_pi fun j => continuous_apply j.castSucc
  have hR : IsOpen R := hU.preimage hi
  let ini (a : R) : U := ⟨Fin.init a.val, a.property⟩
  have hc : Continuous ini := (hi.comp continuous_subtype_val).subtype_mk _
  have hg' (j : Fin k) : Continuous (fun a : R => g j (Fin.init a.val)) :=
    (continuousOn_iff_continuous_domRestrict.mp (hg j)).comp hc
  have hl : Continuous (fun a : R => a.val (Fin.last d)) :=
    (continuous_apply _).comp continuous_subtype_val
  let A := {a : R | (∀ j : Fin k, j.val < b.val → g j (Fin.init a.val) < a.val (Fin.last d)) ∧
      (∀ j : Fin k, b.val ≤ j.val → a.val (Fin.last d) < g j (Fin.init a.val))}
  have ha : IsOpen A := by
    have hleft : IsOpen {a : R | ∀ j : Fin k, j.val < b.val →
        g j (Fin.init a.val) < a.val (Fin.last d)} := by
      have h (j : Fin k) : IsOpen {a : R | j.val < b.val →
        g j (Fin.init a.val) < a.val (Fin.last d)} := by
        by_cases hj : j.val < b.val
        · simpa [hj] using isOpen_lt (hg' j) hl
        · simp [hj]
      simpa only [← ofPred_forall] using isOpen_iInter_of_finite h
    have hright : IsOpen {a : R | ∀ j : Fin k, b.val ≤ j.val →
        a.val (Fin.last d) < g j (Fin.init a.val)} := by
      have h (j : Fin k) : IsOpen {a : R | b.val ≤ j.val →
        a.val (Fin.last d) < g j (Fin.init a.val)} := by
        by_cases hj : b.val ≤ j.val
        · simpa [hj] using isOpen_lt hl (hg' j)
        · simp [hj]
      simpa only [← ofPred_forall] using isOpen_iInter_of_finite h
    exact hleft.inter hright
  convert hR.isOpenMap_subtype_val A ha using 1
  ext a
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨⟨a, ha⟩, hb, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.property, ha⟩

private theorem cell_graph_chart {cells : Set (Cell ℝ n)}
    (levels : CylindricalLevels ℝ cells) (c : cells) :
    ∃ (k : ℕ) (σ : Fin c.val.dimension ⊕ Fin k ≃ Fin n)
      (U : Set (Coords c.val.dimension)) (f : Coords c.val.dimension → Coords k),
      IsOpen U ∧ ContinuousOn f U ∧ GraphChart c.val.carrier σ U f := by
  induction levels with
  | zero =>
    obtain ⟨c, hc⟩ := c
    obtain rfl := mem_singleton_iff.mp hc
    refine ⟨0, finSumFinEquiv, univ, fun _ _ => 0, isOpen_univ, continuousOn_const, ?_⟩
    intro z
    exact iff_of_true trivial ⟨trivial, Subsingleton.elim _ _⟩
  | @succ n cells levels stack ih =>
    obtain ⟨c, b, j, rfl⟩ := c
    obtain ⟨k, σ, U, f, hU, hf, hg⟩ := ih b
    let s := stack b
    choose g hgc hge using chart_cut hf hg s
    cases j with
    | inl j =>
      change ∃ (k' : ℕ) (σ' : Fin b.val.dimension ⊕ Fin k' ≃ Fin (n+1))
        (U' : Set (Coords b.val.dimension)) (f' : Coords b.val.dimension → Coords k'),
        IsOpen U' ∧ ContinuousOn f' U' ∧ GraphChart (sectionCell s j).carrier σ' U' f'
      refine ⟨k+1, sectionIndices σ, U, fun a => Fin.snoc (f a) (g j a), hU, ?_, ?_⟩
      · apply continuousOn_pi.mpr
        intro i
        refine Fin.lastCases ?_ (fun j' => ?_) i
        · simpa using hgc j
        · simpa [Function.comp_def] using (continuous_apply j').comp_continuousOn hf
      · intro z
        change (∃ h : Fin.init z ∈ b.val.carrier,
          z (Fin.last n) = s.cut j ⟨Fin.init z,h⟩) ↔
            freeCoords (sectionIndices σ) z ∈ U ∧ graphCoords (sectionIndices σ) z = _
        rw [free_section, graph_section]
        change _ ↔ freeCoords σ (Fin.init z) ∈ U ∧
          @Fin.snoc k (fun _ => ℝ) (graphCoords σ (Fin.init z)) (z (Fin.last n)) =
          @Fin.snoc k (fun _ => ℝ) (f (freeCoords σ (Fin.init z))) (g j (freeCoords σ (Fin.init z)))
        constructor
        · rintro ⟨hz, hj⟩
          obtain ⟨ha, hb⟩ := (hg _).mp hz
          exact ⟨ha, by rw [hb, hj, chart_cut_eq hg (hge j) ⟨_, hz⟩]⟩
        · rintro ⟨ha, he⟩
          have hb := congrArg Fin.init he
          simp only [Fin.init_snoc] at hb
          have hz := (hg _).mpr ⟨ha, hb⟩
          refine ⟨hz, ?_⟩
          have hl := congrFun he (Fin.last k)
          simpa only [Fin.snoc_last, chart_cut_eq hg (hge j) ⟨_, hz⟩] using hl
    | inr j =>
      let V := {a : Coords (b.val.dimension + 1) | Fin.init a ∈ U ∧
        (∀ i : Fin s.count, i.val < j.val → g i (Fin.init a) < a (Fin.last _)) ∧
        (∀ i : Fin s.count, j.val ≤ i.val → a (Fin.last _) < g i (Fin.init a))}
      refine ⟨k, bandIndices σ, V, f ∘ Fin.init, open_band_domain hU hgc j, ?_, ?_⟩
      · exact hf.comp (continuous_pi fun i => continuous_apply i.castSucc).continuousOn
          (fun _ h => h.1)
      · intro z
        change (∃ h : Fin.init z ∈ b.val.carrier,
          (∀ i : Fin s.count, i.val < j.val → s.cut i ⟨Fin.init z,h⟩ < z (Fin.last n)) ∧
          (∀ i : Fin s.count, j.val ≤ i.val → z (Fin.last n) < s.cut i ⟨Fin.init z,h⟩)) ↔
          freeCoords (bandIndices σ) z ∈ V ∧ graphCoords (bandIndices σ) z =
            f (Fin.init (freeCoords (bandIndices σ) z))
        rw [free_band, graph_band]
        change _ ↔ (_ ∧ _) ∧ _
        simp only [Fin.init_snoc, Fin.snoc_last]
        constructor
        · rintro ⟨hz, hl, hu⟩
          obtain ⟨ha, hb⟩ := (hg _).mp hz
          exact ⟨⟨ha, fun i hi => by simpa only [chart_cut_eq hg (hge i) ⟨_, hz⟩] using hl i hi,
            fun i hi => by simpa only [chart_cut_eq hg (hge i) ⟨_, hz⟩] using hu i hi⟩, hb⟩
        · rintro ⟨⟨ha, hl, hu⟩, hb⟩
          have hz := (hg _).mpr ⟨ha, hb⟩
          exact ⟨hz, fun i hi => by simpa only [chart_cut_eq hg (hge i) ⟨_, hz⟩] using hl i hi,
            fun i hi => by simpa only [chart_cut_eq hg (hge i) ⟨_, hz⟩] using hu i hi⟩


open private definable_domain from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private definable_coordinate_map from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_03
open private dCoordinateEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections

private theorem chart_definable {d k : ℕ} {S : Set (Coords n)} {σ : Fin d ⊕ Fin k ≃ Fin n}
    {U : Set (Coords d)} {f : Coords d → Coords k} (hS : Definable E S)
    (hg : GraphChart S σ U f) :
    DefinableMap E (fun a : U => f a) := by
  apply dCongr (dPull hS σ.symm)
  intro z
  change (∃ a : U, z ∘ Sum.inl = a.val ∧ z ∘ Sum.inr = f a) ↔ z ∘ σ.symm ∈ S
  have hEq : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    funext i
    cases i <;> rfl
  conv_rhs => rw [hEq]
  change _ ↔ assemble σ (z ∘ Sum.inl) (z ∘ Sum.inr) ∈ S
  rw [hg, assemble_free, assemble_graph]
  constructor
  · rintro ⟨a, ha, hf⟩
    rw [ha]
    exact ⟨a.property, hf⟩
  · exact fun ⟨ha, hf⟩ => ⟨⟨_, ha⟩, rfl, hf⟩

private theorem chart_scalar_graph {d k : ℕ} {U : Set (Coords d)} {f : Coords d → Coords k}
    (h : DefinableMap E (fun a : U => f a)) (j : Fin k) :
    ScalarGraph E U (fun a => f a j) := by
  let p : Fin d ⊕ Fin k → (Fin d ⊕ Fin 1) ⊕ Fin k :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  apply dCongr (dEx (dAnd (dPull h p) (dCoordinateEq (Sum.inr j) (Sum.inl (Sum.inr 0)))))
  intro z
  change (_ ∧ _) ↔ ∃ b : Coords k, (∃ a : U, z ∘ Sum.inl = a.val ∧ b = f a) ∧
    b j = z (Sum.inr 0)
  constructor
  · exact fun ⟨ha, he⟩ => ⟨f (z ∘ Sum.inl), ⟨⟨_, ha⟩, rfl, rfl⟩, he⟩
  · rintro ⟨b, ⟨a, ha, rfl⟩, he⟩
    rw [ha]
    exact ⟨a.property, he⟩

private theorem graph_isManifold {d k p : ℕ} {S : Set (Coords n)}
    {σ : Fin d ⊕ Fin k ≃ Fin n} {U : Set (Coords d)} {f : Coords d → Coords k}
    (hp : 0 < p) (hU : IsOpen U) (hf : ContDiffOn ℝ (p : ℕ) f U)
    (hg : GraphChart S σ U f) :
    IsEmbeddedManifold p d S := by
  have hc := Fintype.card_congr σ
  simp at hc
  have hd : d ≤ n := by omega
  have hk : n - d = k := by omega
  subst k
  let e := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => ℝ) σ).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin d) (Fin (n-d)) (fun _ => ℝ))
  exact ⟨hp, hd, fun x _ => ⟨e, U, f, univ, hU, hf, isOpen_univ, mem_univ _,
    fun y _ => hg y⟩⟩

private theorem chart_complement_dimension (ho : IsOMinimal E)
    {d k : ℕ} {S : Set (Coords n)} {σ : Fin d ⊕ Fin k ≃ Fin n}
    {U V : Set (Coords d)} {f : Coords d → Coords k}
    (hg : GraphChart S σ U f) (hUV : U ⊆ closure V)
    (hd : Definable E {z ∈ S | freeCoords σ z ∉ V})
    (hUd : Definable E U) (hVd : Definable E V) :
    intrinsicDimension E {z ∈ S | freeCoords σ z ∉ V} < (d : WithBot ℕ) := by
  let R := {z ∈ S | freeCoords σ z ∉ V}
  let a : R → ↥(U \ V) := fun z =>
    ⟨freeCoords σ z.val, (hg z.val).mp z.property.1 |>.1, z.property.2⟩
  have ha (x : ↥(U \ V)) : assemble σ x.val (f x.val) ∈ R := by
    refine ⟨(hg _).mpr ?_, ?_⟩
    · simpa using x.property.1
    · simpa using x.property.2
  let e : R ≃ (U \ V : Set (Coords d)) :=
    { toFun := a
      invFun := fun x => ⟨_, ha x⟩
      left_inv := fun z => Subtype.ext (by
        change assemble σ (freeCoords σ z.val) (f (freeCoords σ z.val)) = z.val
        rw [← ((hg z.val).mp z.property.1).2, assemble_inverse])
      right_inv := fun z => Subtype.ext (assemble_free σ z.val (f z.val)) }
  have he : DefinableMap E (fun z => (e z).val) :=
    definable_coordinate_map (fun j => σ (.inl j)) hd
  have hDim : intrinsicDimension E R = intrinsicDimension E (U \ V) :=
    intrinsic_dimension_bijection E e he
  change intrinsicDimension E R < _
  rw [hDim]
  apply realDimension_lt_of_empty_interior ho (dAnd hUd (dNot hVd))
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hxU := (interior_subset hx).1
  obtain ⟨y, hy, hyV⟩ := mem_closure_iff.mp (hUV hxU) (interior (U \ V)) isOpen_interior hx
  exact (interior_subset hy).2 hyV

private theorem smooth_piece_of_cell (ho : IsOMinimal E) {p : ℕ} (hp : 0 < p)
    {D : CylindricalDecomposition ℝ n} (hD : IsDefinableDecomposition E D) (c : D.1) :
    ∃ M : Set (Coords n), M ⊆ c.val.carrier ∧ IsDefinableManifold E p c.val.dimension M ∧
      Definable E (c.val.carrier \ M) ∧
      intrinsicDimension E (c.val.carrier \ M) < (c.val.dimension : WithBot ℕ) := by
  obtain ⟨k, σ, U, f, hU, hf, hg⟩ := cell_graph_chart D.2 c
  have hC := definable_cell_carrier hD c
  have hF := chart_definable hC hg
  have hUd := definable_domain hF
  obtain ⟨V, hVsub, hVo, hVd, hVc, hV⟩ :=
    dense_smooth_open_aux ho p (fun j a => f a j) hU hUd (chart_scalar_graph hF)
  let M := {z ∈ c.val.carrier | freeCoords σ z ∈ V}
  have hM : Definable E M := dAnd hC (dPull hVd (fun j => σ (.inl j)))
  have hR : Definable E {z ∈ c.val.carrier | freeCoords σ z ∉ V} :=
    dAnd hC (dNot (dPull hVd (fun j => σ (.inl j))))
  have hEq : c.val.carrier \ M = {z ∈ c.val.carrier | freeCoords σ z ∉ V} := by
    ext z
    change (_ ∧ ¬ (_ ∧ _)) ↔ (_ ∧ ¬ _)
    tauto
  refine ⟨M, fun _ h => h.1, ⟨hM, graph_isManifold (σ := σ) hp hVo (contDiffOn_pi.mpr hV) ?_⟩,
    hEq ▸ hR, hEq ▸ chart_complement_dimension ho hg hVc hR hUd hVd⟩
  intro z
  change (_ ∧ _) ↔ _
  rw [hg z]
  exact ⟨fun ⟨⟨_, hf'⟩, hv⟩ => ⟨hv, hf'⟩,
    fun ⟨hv, hf'⟩ => ⟨⟨hVsub hv, hf'⟩, hv⟩⟩


private def SmoothPartition (E : Expansion.{0,v,w} ℝ) (p : ℕ) (S : Set (Coords n))
    (P : Finset (Set (Coords n))) : Prop :=
  (∀ T ∈ P, T.Nonempty ∧ ∃ d, IsDefinableManifold E p d T) ∧
  (∀ T ∈ P, ∀ T' ∈ P, T ≠ T' → Disjoint T T') ∧
  ∀ x, x ∈ S ↔ ∃ T ∈ P, x ∈ T

private theorem SmoothPartition.subset {p : ℕ} {S : Set (Coords n)}
    {P : Finset (Set (Coords n))} (h : SmoothPartition E p S P)
    {T : Set (Coords n)} (hT : T ∈ P) : T ⊆ S :=
  fun x hx => (h.2.2 x).2 ⟨T, hT, hx⟩

private theorem SmoothPartition.empty (p : ℕ) :
    SmoothPartition E p (∅ : Set (Coords n)) ∅ := by
  simp [SmoothPartition]

private theorem SmoothPartition.add_piece {p : ℕ} {S M : Set (Coords n)}
    (hM : M ⊆ S) {d : ℕ} (hMd : IsDefinableManifold E p d M)
    {P : Finset (Set (Coords n))} (h : SmoothPartition E p (S \ M) P) :
    ∃ P', SmoothPartition E p S P' := by
  classical
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · exact ⟨P, by simpa using h⟩
  refine ⟨insert M P, ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact ⟨hMne, d, hMd⟩
    · exact h.1 T hT
  · intro T hT K hK hne
    rcases Finset.mem_insert.mp hT with rfl | ht
    · rcases Finset.mem_insert.mp hK with rfl | hk
      · exact (hne rfl).elim
      · exact disjoint_left.mpr fun _ hz hw => (h.subset hk hw).2 hz
    · rcases Finset.mem_insert.mp hK with rfl | hk
      · exact disjoint_left.mpr fun _ hz hw => (h.subset ht hz).2 hw
      · exact h.2.1 T ht K hk hne
  · intro x
    constructor
    · intro hx
      by_cases hm : x ∈ M
      · exact ⟨M, Finset.mem_insert_self M P, hm⟩
      · obtain ⟨T, ht, hxt⟩ := (h.2.2 x).mp ⟨hx, hm⟩
        exact ⟨T, Finset.mem_insert_of_mem ht, hxt⟩
    · rintro ⟨T, hT, hx⟩
      rcases Finset.mem_insert.mp hT with rfl | hT
      · exact hM hx
      · exact (h.subset hT hx).1

private theorem SmoothPartition.combine {p : ℕ} {ι : Type*} [Fintype ι]
    (C : ι → Set (Coords n)) (hdis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (P : ι → Finset (Set (Coords n))) (h : ∀ i, SmoothPartition E p (C i) (P i)) :
    ∃ T : Finset (Set (Coords n)), SmoothPartition E p (⋃ i, C i) T ∧
      ∀ S ∈ T, ∃ i, S ∈ P i := by
  classical
  let T := Finset.univ.biUnion P
  have hT (S : Set (Coords n)) : S ∈ T ↔ ∃ i, S ∈ P i := by simp [T]
  refine ⟨T, ⟨?_, ?_, ?_⟩, fun S hs => (hT S).mp hs⟩
  · intro S hs
    obtain ⟨i, hi⟩ := (hT S).mp hs
    exact (h i).1 S hi
  · intro S hs R hr hne
    obtain ⟨i, hi⟩ := (hT S).mp hs
    obtain ⟨j, hj⟩ := (hT R).mp hr
    by_cases he : i = j
    · subst j
      exact (h i).2.1 S hi R hj hne
    · exact (hdis i j he).mono ((h i).subset hi) ((h j).subset hj)
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨S, hS, hxS⟩ := ((h i).2.2 x).mp hi
      exact ⟨S, (hT S).mpr ⟨i, hS⟩, hxS⟩
    · rintro ⟨S, hS, hxS⟩
      obtain ⟨i, hi⟩ := (hT S).mp hS
      exact mem_iUnion.mpr ⟨i, (h i).subset hi hxS⟩

private theorem disjoint_cells {D : CylindricalDecomposition ℝ n} (c b : D.1) (h : c ≠ b) :
    Disjoint c.val.carrier b.val.carrier := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, _, hu⟩ := decompositionPartition D x
  exact h ((hu c hx).trans (hu b hy).symm)

private theorem smooth_partition_of_set (ho : IsOMinimal E) {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ∀ S : Set (Coords n), Definable E S → intrinsicDimension E S < (m : WithBot ℕ) →
      ∃ P, SmoothPartition E p S P := by
  classical
  induction m with
  | zero =>
    intro S _ hd
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, SmoothPartition.empty p⟩
    · obtain ⟨d, _, h⟩ := intrinsic_dimension_attained E ho hne
      rw [show intrinsicDimension E S = (d : WithBot ℕ) from h] at hd
      exact (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le d)) hd).elim
  | succ m ih =>
    intro S hS hdim
    obtain ⟨D, hD, hC⟩ := cell_decomposition E ho n {S} (finite_singleton S)
      (fun T hT => (mem_singleton_iff.mp hT).symm ▸ hS)
    let I := {c : D.1 // c.val.carrier ⊆ S}
    let : Finite D.1 := (decompositionFinite D).to_subtype
    let := Fintype.ofFinite I
    have hP (c : I) : ∃ P, SmoothPartition E p c.val.val.carrier P := by
      obtain ⟨M, hM, hMd, hR, hRd⟩ := smooth_piece_of_cell ho hp hD c.val
      have hc := intrinsic_dimension_cell E ho D hD c.val
      have hle := (intrinsic_dimension_mono E ho c.property).trans_lt hdim
      rw [show intrinsicDimension E c.val.val.carrier = (c.val.val.dimension : WithBot ℕ) from hc] at hle
      have hc' : (c.val.val.dimension : WithBot ℕ) ≤ (m : WithBot ℕ) :=
        WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hle))
      obtain ⟨P, hP⟩ := ih _ hR (hRd.trans_le hc')
      exact SmoothPartition.add_piece hM hMd hP
    choose P hP using hP
    have hdis (c b : I) (h : c ≠ b) : Disjoint c.val.val.carrier b.val.val.carrier :=
      disjoint_cells c.val b.val (fun e => h (Subtype.ext e))
    obtain ⟨B, hB, _⟩ := SmoothPartition.combine _ hdis P hP
    have hEq : (⋃ c : I, c.val.val.carrier) = S := by
      ext x
      constructor
      · rintro hx
        obtain ⟨c, hc⟩ := mem_iUnion.mp hx
        exact c.property hc
      · intro hx
        obtain ⟨c, hc, _⟩ := decompositionPartition D x
        have hsub := compatible_cell_subset hC (mem_singleton S) c hc hx
        exact mem_iUnion.mpr ⟨⟨c, hsub⟩, hc⟩
    exact ⟨B, hEq ▸ hB⟩

theorem compatible_smooth_partition : compatibleSmoothPartitionStatement.{v,w} := by
  classical
  intro E ho n p hp A hA
  obtain ⟨D, hD, hC⟩ := cell_decomposition E ho n (A : Set (Set (Coords n))) A.finite_toSet hA
  let : Finite D.1 := (decompositionFinite D).to_subtype
  let := Fintype.ofFinite D.1
  have hP (c : D.1) : ∃ P, SmoothPartition E p c.val.carrier P :=
    smooth_partition_of_set ho hp (n + 1) _ (definable_cell_carrier hD c)
      ((intrinsic_dimension_le_ambient E ho _).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
  choose P hP using hP
  obtain ⟨B, hB, hB'⟩ := SmoothPartition.combine _
    (fun c b h => disjoint_cells c b h) P hP
  have hUniv : (⋃ c : D.1, c.val.carrier) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨c, hc, _⟩ := decompositionPartition D x
    exact mem_iUnion.mpr ⟨c, hc⟩
  refine ⟨B, hB.1, hB.2.1, ?_, ?_⟩
  · ext x
    change x ∈ (⋃ T ∈ B, T) ↔ x ∈ (univ : Set (Coords n))
    exact ⟨fun _ => mem_univ _, fun _ => by
      have hx : x ∈ ⋃ c : D.1, c.val.carrier := hUniv.symm ▸ mem_univ x
      obtain ⟨T, hT, hxT⟩ := (hB.2.2 x).mp hx
      exact mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨hT, hxT⟩⟩⟩
  · intro S hS
    refine ⟨B.filter (fun T => T ⊆ S), Finset.filter_subset _ _, ?_⟩
    ext x
    simp only [mem_iUnion, Finset.mem_filter]
    constructor
    · intro hx
      have hxB : x ∈ ⋃ c : D.1, c.val.carrier := by rw [hUniv]; exact mem_univ _
      obtain ⟨T, hT, hxT⟩ := (hB.2.2 x).mp hxB
      obtain ⟨c, hc⟩ := hB' T hT
      have hsub := compatible_cell_subset hC hS c ((hP c).subset hc hxT) hx
      exact ⟨T, ⟨hT, ((hP c).subset hc).trans hsub⟩, hxT⟩
    · rintro ⟨T, ⟨_, hsub⟩, hx⟩
      exact hsub hx

end

end JointGeometry.GEO13
