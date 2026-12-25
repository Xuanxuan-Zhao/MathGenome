import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Homology
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_HigherDiagonals
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.AlgebraicTopology.ExtraDegeneracy

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology AlgebraicTopology.DoldKan
open scoped Simplicial TensorProduct DoldKan BigOperators

universe w

namespace JointGeometry.HigherDiagonals
open JointGeometry.HigherDiagonals.Specs
open P202Specs.SingularChains (chainMap)

abbrev comparison := @Specs.Expected.comparison

theorem comparison_maps : Specs.Expected.comparison_maps.{w} :=
  fun _ => ⟨rfl, rfl⟩

theorem singularAlexanderWhitney : Specs.Expected.singularAlexanderWhitney.{w} := by
  intro D hD X n
  apply Finsupp.lhom_ext
  intro s r
  funext j
  have hs : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by
    simp
  change D (singular X) n (((projection (singular X)).f n).hom (Finsupp.single s r)) j =
    totalProjection X n (Homology.alexanderWhitney F₂ X X n
      (((chainMap F₂ F₂ (diagonal X)).f n).hom (Finsupp.single s r))) j
  rw [hs]
  simp only [map_smul, Pi.smul_apply]
  congr 1
  change D (singular X) n (chainClass (singular X) s) j =
    totalProjection X n
      (Homology.alexanderWhitney F₂ X X n
        (((chainMap F₂ F₂ (diagonal X)).f n).hom (Finsupp.single s 1))) j
  rw [hD]
  change _ = totalProjection X n (Homology.alexanderWhitney F₂ X X n
    (Finsupp.mapDomain (P202Specs.AlexanderWhitney.postSimplex (diagonal X) n)
      (Finsupp.single s 1))) j
  rw [Finsupp.mapDomain_single]
  simp only [Homology.alexanderWhitney, Homology.Specs.alexanderWhitney]
  change _ = TensorProduct.map _ _ (P202Specs.AlexanderWhitney.aw F₂ X X n
    (Finsupp.single (P202Specs.AlexanderWhitney.postSimplex (diagonal X) n s) 1) j)
  rw [P202.AlexanderWhitney.formula]
  simp only [one_smul, P202Specs.AlexanderWhitney.awComponent, TensorProduct.map_tmul]
  rfl

/-- The retained vertices of a face, read in increasing order. -/
private def restrict (S : SSet.{w}) {n p : ℕ} (s : S _⦋n⦌)
    (A : Finset (Fin (n+1))) (h : A.card = p+1) : S _⦋p⦌ :=
  S.map (op (SimplexCategory.Hom.mk (A.orderEmbOfFin h).toOrderHom : ⦋p⦌ ⟶ ⦋n⦌)) s

/-- Parity of a vertex plus its one-based position in the deletion set. -/
private def evenDeletions {n : ℕ} (U : Finset (Fin (n+1))) : Finset (Fin (n+1)) :=
  U.filter (fun u => (u.val + (U.filter (· < u)).card + 1) % 2 = 0)

/-- One term of the parity formula, expressed in the indicated bidegree. -/
private def diagonalTerm (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌)
    (U : Finset (Fin (n+1))) (p q : ℕ) : C S p ⊗[F₂] C S q :=
  let left := (evenDeletions U)ᶜ
  let right := (U \ evenDeletions U)ᶜ
  if hp : left.card = p+1 then
    if hq : right.card = q+1 then
      chainClass S (restrict S s left hp) ⊗ₜ[F₂] chainClass S (restrict S s right hq)
    else 0
  else 0

/-- The explicit formula on a simplex before linear extension. -/
def simplexDiagonal (S : SSet.{w}) (i n : ℕ) (s : S _⦋n⦌) : Total S (n+i) :=
  fun j => if i ≤ n then
    ∑ U ∈ (Finset.univ : Finset (Fin (n+1))).powersetCard (n-i),
      diagonalTerm S s U j.val.1 j.val.2
  else 0

private theorem restrict_univ (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌)
    (h : (Finset.univ : Finset (Fin (n+1))).card = n+1) :
    restrict S s Finset.univ h = s := by
  have hId : SimplexCategory.Hom.mk
      ((Finset.univ : Finset (Fin (n+1))).orderEmbOfFin h).toOrderHom = 𝟙 ⦋n⦌ := by
    apply SimplexCategory.Hom.ext
    exact congrArg OrderEmbedding.toOrderHom
      (Finset.orderEmbOfFin_unique' h (f := (OrderIso.refl _).toOrderEmbedding) (fun _ => Finset.mem_univ _)).symm
  rw [restrict, hId]
  change S.map (𝟙 (op ⦋n⦌)) s = s
  simp

theorem simplexDiagonal_above (S : SSet.{w}) {i n : ℕ} (s : S _⦋n⦌) (h : n < i) :
    simplexDiagonal S i n s = 0 := by
  funext j
  simp [simplexDiagonal, Nat.not_le.mpr h]

theorem simplexDiagonal_top (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌) :
    simplexDiagonal S n n s ⟨(n,n), rfl⟩ = chainClass S s ⊗ₜ[F₂] chainClass S s := by
  simp [simplexDiagonal, diagonalTerm, evenDeletions, restrict_univ]

theorem simplexDiagonal_top_other (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌)
    (j : Split (n+n)) (hj : j.val ≠ (n,n)) : simplexDiagonal S n n s j = 0 := by
  have hp : n ≠ j.val.1 := by
    intro h
    apply hj
    have := j.property
    exact Prod.ext (by omega) (by omega)
  simp [simplexDiagonal, diagonalTerm, evenDeletions, hp]

/-- Linear extension to the alternating-face model. -/
def rawDiagonal (S : SSet.{w}) (i n : ℕ) :
    (raw S).X n →ₗ[F₂] Total S (n+i) :=
  Finsupp.lsum F₂ (fun s => LinearMap.toSpanSingleton F₂ _ (simplexDiagonal S i n s))

/-- Restriction of the linear extension to normalized Moore chains. -/
def higherDiagonal (i : ℕ) : Operation.{w} i :=
  fun S n => (rawDiagonal S i n).comp ((inclusion S).f n).hom

private abbrev freeMap {S T : SSet.{w}} (f : S ⟶ T) :=
  Functor.whiskerRight f (P202Specs.SingularChains.finsuppFunctor F₂ F₂)

private theorem normalizedMap_class {S T : SSet.{w}} (f : S ⟶ T) (n : ℕ)
    (s : S _⦋n⦌) :
    (normalizedMap f).f n (chainClass S s) = chainClass T (f.app (op ⦋n⦌) s) := by
  have e := congrArg (fun g => g.f n) (PInftyToNormalizedMooreComplex_naturality (freeMap f))
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) (Finsupp.single s (1 : F₂))
  change (projection T).f n
    (Finsupp.mapDomain (f.app (op ⦋n⦌)) (Finsupp.single s 1)) =
      (normalizedMap f).f n (chainClass S s) at h
  rw [Finsupp.mapDomain_single] at h
  exact h.symm

private theorem restrict_map {S T : SSet.{w}} (f : S ⟶ T)
    {n p : ℕ} (s : S _⦋n⦌) (A : Finset (Fin (n+1))) (h : A.card = p+1) :
    f.app (op ⦋p⦌) (restrict S s A h) = restrict T (f.app (op ⦋n⦌) s) A h :=
  f.naturality_apply _ s

theorem simplexDiagonal_natural {S T : SSet.{w}} (f : S ⟶ T)
    (i n : ℕ) (s : S _⦋n⦌) :
    totalMap f (n+i) (simplexDiagonal S i n s) =
      simplexDiagonal T i n (f.app (op ⦋n⦌) s) := by
  funext j
  change TensorProduct.map ((normalizedMap f).f j.val.1).hom
    ((normalizedMap f).f j.val.2).hom (simplexDiagonal S i n s j) =
    simplexDiagonal T i n (f.app (op ⦋n⦌) s) j
  by_cases hi : i ≤ n
  · simp only [simplexDiagonal, hi, ite_true, map_sum]
    apply Finset.sum_congr rfl
    intro U _
    unfold diagonalTerm
    dsimp only
    by_cases hp : (evenDeletions U)ᶜ.card = j.val.1+1
    · by_cases hq : (U \ evenDeletions U)ᶜ.card = j.val.2+1
      · simp only [dite_eq_left hp, dite_eq_left hq, TensorProduct.map_tmul,
          normalizedMap_class, restrict_map]
      · simp only [dite_eq_left hp, dite_eq_right hq, map_zero]
    · simp only [dite_eq_right hp, map_zero]
  · simp [simplexDiagonal, hi]

private theorem rawDiagonal_single (S : SSet.{w}) (i n : ℕ)
    (s : S _⦋n⦌) (r : F₂) :
    rawDiagonal S i n (Finsupp.single s r) = r • simplexDiagonal S i n s := by
  change Finsupp.lsum F₂ _ (Finsupp.single s r) = _
  rw [Finsupp.lsum_single]
  rfl

theorem higherDiagonal_natural (i : ℕ) : Natural (higherDiagonal.{w} i) := by
  intro S T f n x
  have hIncl := congrArg (fun g => g.f n) ((inclusionOfMooreComplex _).naturality (freeMap f))
  have hInclApply := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hIncl) x
  change (inclusion T).f n ((normalizedMap f).f n x) =
    (Finsupp.lmapDomain F₂ F₂ (f.app (op ⦋n⦌))) ((inclusion S).f n x) at hInclApply
  change totalMap f (n+i) (rawDiagonal S i n ((inclusion S).f n x)) =
    rawDiagonal T i n ((inclusion T).f n ((normalizedMap f).f n x))
  rw [hInclApply]
  generalize (inclusion S).f n x = y
  change _ = rawDiagonal T i n (Finsupp.lmapDomain F₂ F₂ _ y)
  have hRaw : (totalMap f (n+i)).comp (rawDiagonal S i n) =
      (rawDiagonal T i n).comp (Finsupp.lmapDomain F₂ F₂ (f.app (op ⦋n⦌))) := by
    apply Finsupp.lhom_ext
    intro s r
    change totalMap f (n+i) (rawDiagonal S i n (Finsupp.single s r)) =
      rawDiagonal T i n (Finsupp.mapDomain (f.app (op ⦋n⦌)) (Finsupp.single s r))
    rw [Finsupp.mapDomain_single, rawDiagonal_single, rawDiagonal_single, map_smul,
      simplexDiagonal_natural]
  exact LinearMap.congr_fun hRaw y

private theorem class_of_noninjective (S : SSet.{w}) {p n : ℕ}
    (f : ⦋p⦌ ⟶ ⦋n⦌) (hf : ¬Function.Injective f.toOrderHom)
    (s : S _⦋n⦌) : chainClass S (S.map f.op s) = 0 := by
  have e := degeneracy_comp_PInfty (freeChains S) p f
    (fun hm => hf (SimplexCategory.mono_iff_injective.1 hm))
  have hc : (freeChains S).map f.op ≫ (projection S).f p = 0 := by
    rw [← cancel_mono ((inclusion S).f p), Category.assoc, zero_comp]
    have hh := congrArg (fun g => g.f p)
      (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap (freeChains S))
    change (projection S).f p ≫ (inclusion S).f p = _ at hh
    rw [hh]
    exact e
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc) (Finsupp.single s (1 : F₂))
  change (projection S).f p (Finsupp.mapDomain (S.map f.op) (Finsupp.single s 1)) = 0 at h
  rw [Finsupp.mapDomain_single] at h
  exact h

private theorem evenDeletions_adjacent {n : ℕ} (U : Finset (Fin (n+2)))
    (j : Fin (n+1)) (hj : j.castSucc ∈ U) (hj' : j.succ ∈ U) :
    j.castSucc ∈ evenDeletions U ↔ j.succ ∈ evenDeletions U := by
  classical
  have hlt : U.filter (· < j.succ) = insert j.castSucc (U.filter (· < j.castSucc)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    rw [Fin.lt_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    constructor
    · rintro ⟨hx, h⟩
      by_cases he : x.val = j.val
      · exact Or.inl (Fin.ext he)
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (rfl | ⟨hx, h⟩)
      · exact ⟨hj, by simp⟩
      · exact ⟨hx, by omega⟩
  simp only [evenDeletions, Finset.mem_filter, hj, hj', true_and, hlt,
    Finset.card_insert_of_notMem (show j.castSucc ∉ U.filter (· < j.castSucc) by simp),
    Fin.val_castSucc, Fin.val_succ]
  omega

private theorem restrict_degenerate_class (S : SSet.{w}) {n p : ℕ}
    (s : S _⦋n⦌) (j : Fin (n+1)) (A : Finset (Fin (n+2))) (h : A.card = p+1)
    (ha : j.castSucc ∈ A) (hb : j.succ ∈ A) :
    chainClass S (restrict S (S.σ j s) A h) = 0 := by
  let k : ⦋p⦌ ⟶ ⦋n+1⦌ := SimplexCategory.Hom.mk (A.orderEmbOfFin h).toOrderHom
  have hσ : (SimplexCategory.σ j).toOrderHom j.castSucc =
      (SimplexCategory.σ j).toOrderHom j.succ := by
    simp [SimplexCategory.σ, Fin.predAbove]
  have hk : ¬Function.Injective (k ≫ SimplexCategory.σ j).toOrderHom := by
    intro hInj
    obtain ⟨a, ha'⟩ := Set.ext_iff.mp (Finset.range_orderEmbOfFin A h) j.castSucc |>.2 ha
    obtain ⟨b, hb'⟩ := Set.ext_iff.mp (Finset.range_orderEmbOfFin A h) j.succ |>.2 hb
    have hEq : a = b := hInj (by
      change (SimplexCategory.σ j).toOrderHom (A.orderEmbOfFin h a) =
        (SimplexCategory.σ j).toOrderHom (A.orderEmbOfFin h b)
      rw [ha', hb', hσ])
    have hVal := ha'.symm.trans (hEq ▸ hb')
    exact (ne_of_lt (show j.castSucc < j.succ from Fin.lt_def.mpr (by simp))) hVal
  have h := class_of_noninjective S (k ≫ SimplexCategory.σ j) hk s
  rw [op_comp, S.map_comp] at h
  exact h

private theorem adjacent_retained {n : ℕ} (U : Finset (Fin (n+2))) (j : Fin (n+1)) :
    (j.castSucc ∈ (evenDeletions U)ᶜ ∧ j.succ ∈ (evenDeletions U)ᶜ) ∨
    (j.castSucc ∈ (U \ evenDeletions U)ᶜ ∧ j.succ ∈ (U \ evenDeletions U)ᶜ) := by
  simp only [Finset.mem_compl, Finset.mem_sdiff]
  by_cases ha : j.castSucc ∈ evenDeletions U
  · right
    refine ⟨fun h => h.2 ha, fun h => h.2 ?_⟩
    exact (evenDeletions_adjacent U j (Finset.mem_filter.mp ha).1 h.1).mp ha
  · by_cases hb : j.succ ∈ evenDeletions U
    · right
      refine ⟨fun h => ha ?_, fun h => h.2 hb⟩
      exact (evenDeletions_adjacent U j h.1 (Finset.mem_filter.mp hb).1).mpr hb
    · exact Or.inl ⟨ha, hb⟩

private theorem simplexDiagonal_degenerate (S : SSet.{w}) (i n : ℕ)
    (j : Fin (n+1)) (s : S _⦋n⦌) : simplexDiagonal S i (n+1) (S.σ j s) = 0 := by
  funext k
  by_cases hi : i ≤ n+1
  · simp only [simplexDiagonal, hi, ite_true, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro U _
    unfold diagonalTerm
    dsimp only
    by_cases hp : (evenDeletions U)ᶜ.card = k.val.1+1
    · by_cases hq : (U \ evenDeletions U)ᶜ.card = k.val.2+1
      · rw [dite_eq_left hp, dite_eq_left hq]
        rcases adjacent_retained U j with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [restrict_degenerate_class S s j _ hp ha hb, TensorProduct.zero_tmul]
        · rw [restrict_degenerate_class S s j _ hq ha hb, TensorProduct.tmul_zero]
      · rw [dite_eq_left hp, dite_eq_right hq]
    · rw [dite_eq_right hp]
  · simp [simplexDiagonal, hi]

private theorem rawDiagonal_vanishes (S : SSet.{w}) (i n : ℕ) :
    DegeneraciesVanish (X := freeChains S)
      (ModuleCat.ofHom (rawDiagonal S i n) :
        (freeChains S) _⦋n⦌ ⟶ ModuleCat.of F₂ (Total S (n+i))) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [degeneraciesVanish_succ_iff]
    intro j
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro s r
    change rawDiagonal S i (n+1) (Finsupp.mapDomain (S.σ j) (Finsupp.single s r)) = 0
    rw [Finsupp.mapDomain_single, rawDiagonal_single, simplexDiagonal_degenerate, smul_zero]

private theorem rawDiagonal_factor (S : SSet.{w}) (i n : ℕ) :
    (higherDiagonal i S n).comp ((projection S).f n).hom = rawDiagonal S i n := by
  let f : (freeChains S) _⦋n⦌ ⟶ ModuleCat.of F₂ (Total S (n+i)) :=
    ModuleCat.ofHom (rawDiagonal S i n)
  have hQ := (degeneraciesVanish_iff_QInfty_f_comp f).1 (rawDiagonal_vanishes S i n)
  have hP : (PInfty (X := freeChains S)).f n ≫ f = f := by
    have e := congrArg (fun g => g ≫ f) (PInfty_f_add_QInfty_f (X := freeChains S) n)
    simpa only [Preadditive.add_comp, hQ, add_zero, Category.id_comp] using e
  have hPi := congrArg (fun g => g.f n)
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap (freeChains S))
  change (projection S).f n ≫ (inclusion S).f n = _ at hPi
  rw [← hPi, Category.assoc] at hP
  exact congrArg ModuleCat.Hom.hom hP

theorem higherDiagonal_class (S : SSet.{w}) (i n : ℕ) (s : S _⦋n⦌) :
    higherDiagonal i S n (chainClass S s) = simplexDiagonal S i n s := by
  have h := LinearMap.congr_fun (rawDiagonal_factor S i n) (Finsupp.single s 1)
  change higherDiagonal i S n (chainClass S s) = rawDiagonal S i n (Finsupp.single s 1) at h
  rw [h, rawDiagonal_single, one_smul]

theorem higherDiagonal_above (S : SSet.{w}) {i n : ℕ} (s : S _⦋n⦌) (h : n < i) :
    higherDiagonal i S n (chainClass S s) = 0 := by
  rw [higherDiagonal_class, simplexDiagonal_above S s h]

theorem higherDiagonal_top (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌) :
    higherDiagonal n S n (chainClass S s) ⟨(n,n), rfl⟩ =
      chainClass S s ⊗ₜ[F₂] chainClass S s := by
  rw [higherDiagonal_class, simplexDiagonal_top]

theorem higherDiagonal_top_other (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌)
    (j : Split (n+n)) (hj : j.val ≠ (n,n)) :
    higherDiagonal n S n (chainClass S s) j = 0 := by
  rw [higherDiagonal_class, simplexDiagonal_top_other S s j hj]

private theorem evenDeletions_erase {n : ℕ} (a : Fin (n+1)) :
    evenDeletions (Finset.univ.erase a) = Finset.Ioi a := by
  ext u
  have heq : (Finset.univ.erase a).filter (· < u) = (Finset.Iio u).erase a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
  simp only [evenDeletions, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    heq, Finset.mem_Ioi]
  by_cases h : a < u
  · have hcard := Finset.card_erase_of_mem (s := Finset.Iio u) (Finset.mem_Iio.mpr h)
    rw [Fin.card_Iio] at hcard
    rw [hcard, iff_true_intro h]
    exact iff_true_intro ⟨ne_of_gt h, by have := Fin.lt_def.mp h; omega⟩
  · rw [Finset.erase_eq_of_notMem (fun hm => h (Finset.mem_Iio.mp hm)), Fin.card_Iio,
      iff_false_intro h]
    exact iff_false_intro (fun hh => by have := hh.2; omega)

private theorem leftRetained_erase {n : ℕ} (a : Fin (n+1)) :
    (evenDeletions (Finset.univ.erase a))ᶜ = Finset.Iic a := by
  rw [evenDeletions_erase]
  ext u
  simp

private theorem rightRetained_erase {n : ℕ} (a : Fin (n+1)) :
    ((Finset.univ.erase a) \ evenDeletions (Finset.univ.erase a))ᶜ = Finset.Ici a := by
  rw [evenDeletions_erase]
  ext u
  simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_erase,
    Finset.mem_univ, and_true, Finset.mem_Ioi, Finset.mem_Ici]
  exact ⟨fun h => le_of_not_gt (fun hlt => h ⟨ne_of_lt hlt, not_lt_of_ge hlt.le⟩),
    fun h hp => hp.2 (lt_of_le_of_ne h (Ne.symm hp.1))⟩

private theorem restrict_Iic (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌) (a : Fin (n+1))
    (h : (Finset.Iic a).card = a.val+1) :
    restrict S s (Finset.Iic a) h = front S s a.val (by omega) := by
  unfold restrict front
  have e := Finset.orderEmbOfFin_unique h
    (f := fun x : Fin (a.val+1) => (⟨x.val, by omega⟩ : Fin (n+1)))
    (fun x => Finset.mem_Iic.mpr (Fin.le_def.mpr (show x.val ≤ a.val by omega)))
    (fun x y hxy => Fin.lt_def.mpr (Fin.lt_def.mp hxy))
  apply congrArg (fun (k : _ ⟶ ⦋n⦌) => S.map k.op s)
  apply SimplexCategory.Hom.ext
  ext x
  simpa [P202Specs.AlexanderWhitney.intervalInclusion] using congrArg Fin.val (congrFun e x).symm

private theorem restrict_Ici (S : SSet.{w}) {n : ℕ} (s : S _⦋n⦌) (a : Fin (n+1))
    (q : ℕ) (h : a.val+q = n) (hc : (Finset.Ici a).card = q+1) :
    restrict S s (Finset.Ici a) hc = back S s a.val q h := by
  unfold restrict back
  have e := Finset.orderEmbOfFin_unique hc
    (f := fun x : Fin (q+1) => (⟨a.val+x.val, by omega⟩ : Fin (n+1)))
    (fun x => Finset.mem_Ici.mpr (Fin.le_def.mpr (by simp)))
    (fun x y hxy => Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hxy) _))
  apply congrArg (fun (k : _ ⟶ ⦋n⦌) => S.map k.op s)
  apply SimplexCategory.Hom.ext
  ext x
  simpa [P202Specs.AlexanderWhitney.intervalInclusion] using congrArg Fin.val (congrFun e x).symm

private theorem diagonalTerm_erase (S : SSet.{w}) {n : ℕ}
    (s : S _⦋n⦌) (a : Fin (n+1)) (p q : ℕ) (h : p+q = n) :
    diagonalTerm S s (Finset.univ.erase a) p q =
      if a.val = p then
        chainClass S (front S s p (by omega)) ⊗ₜ[F₂] chainClass S (back S s p q h)
      else 0 := by
  unfold diagonalTerm
  simp only [leftRetained_erase, rightRetained_erase, Fin.card_Iic]
  by_cases hp : a.val = p
  · subst p
    have hc : (Finset.Ici a).card = q+1 := by rw [Fin.card_Ici]; omega
    simp only [ite_true, hc, dite_true]
    rw [restrict_Iic, restrict_Ici S s a q h]
  · have hp' : a.val+1 ≠ p+1 := by omega
    simp only [dite_eq_right hp', ite_eq_right hp]

theorem higherDiagonal_zero_isAlexanderWhitney :
    IsAlexanderWhitney (higherDiagonal.{w} 0) := by
  intro S n s j
  rw [higherDiagonal_class]
  have hj := j.property
  let a : Fin (n+1) := ⟨j.val.1, by omega⟩
  have ha : (Finset.univ : Finset (Fin (n+1))).erase a ∈
      (Finset.univ : Finset (Fin (n+1))).powersetCard n := by
    simp [Finset.mem_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ a)]
  simp only [simplexDiagonal, Nat.zero_le, ite_true, Nat.sub_zero]
  rw [Finset.sum_eq_single_of_mem _ ha]
  · rw [diagonalTerm_erase S s a _ _ hj, ite_eq_left rfl]
  · intro U hU hUa
    have hcard : U.card = n := (Finset.mem_powersetCard.mp hU).2
    have hc : (Uᶜ : Finset (Fin (n+1))).card = 1 := by simp [Finset.card_compl, hcard]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
    have hUb : U = Finset.univ.erase b := by
      rw [← compl_compl U, hb]
      ext x
      simp
    rw [hUb, diagonalTerm_erase S s b _ _ hj]
    refine ite_eq_right (fun hp => hUa ?_)
    rw [hUb, show b = a from Fin.ext hp]

private theorem class_ext (S : SSet.{w}) (n : ℕ)
    {M : Type*} [AddCommGroup M] [Module F₂ M] {f g : C S n →ₗ[F₂] M}
    (h : ∀ s : S _⦋n⦌, f (chainClass S s) = g (chainClass S s)) : f = g := by
  have hp : f.comp ((projection S).f n).hom = g.comp ((projection S).f n).hom := by
    apply Finsupp.lhom_ext
    intro s r
    have hs : Finsupp.single s r = r • Finsupp.single s (1 : F₂) := by simp
    change f (((projection S).f n).hom (Finsupp.single s r)) =
      g (((projection S).f n).hom (Finsupp.single s r))
    rw [hs, map_smul, map_smul, map_smul]
    exact congrArg (r • ·) (h s)
  ext x
  have hs := congrArg (fun k => k.f n) (splitMonoInclusionOfMooreComplexMap (freeChains S)).id
  have he := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) x
  change (projection S).f n ((inclusion S).f n x) = x at he
  simpa only [LinearMap.comp_apply, he] using
    LinearMap.congr_fun hp ((inclusion S).f n x)

private theorem sign_smul {M : Type*} [AddCommGroup M] [Module F₂ M] (i : ℕ) (x : M) :
    (-1 : ℤ)^i • x = x := by
  induction i with
  | zero => simp
  | succ i hi => rw [pow_succ, mul_comm, mul_smul, hi, neg_one_zsmul, ZModModule.neg_eq_self]

private theorem class_boundary (S : SSet.{w}) (n : ℕ) (s : S _⦋n+1⦌) :
    ((normalized S).d (n+1) n).hom (chainClass S s) =
      ∑ j : Fin (n+2), chainClass S (S.δ j s) := by
  have h := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom ((projection S).comm (n+1) n).symm) (Finsupp.single s (1 : F₂))
  change (projection S).f n (((raw S).d (n+1) n).hom (Finsupp.single s 1)) =
    ((normalized S).d (n+1) n).hom (chainClass S s) at h
  rw [← h]
  have hd : ((raw S).d (n+1) n).hom (Finsupp.single s 1) =
      ∑ j : Fin (n+2), Finsupp.single (S.δ j s) 1 := by
    change ((AlternatingFaceMapComplex.obj (freeChains S)).d (n+1) n).hom
      (Finsupp.single s 1) = _
    rw [AlternatingFaceMapComplex.obj_d_eq]
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, sign_smul]
    apply Finset.sum_congr rfl
    intro j _
    change Finsupp.mapDomain (S.δ j) (Finsupp.single s 1) = _
    exact Finsupp.mapDomain_single
  rw [hd]
  exact map_sum ((projection S).f n).hom _ _

open P202Specs.AlexanderWhitney (intervalInclusion)
open P202.AlexanderWhitney (front_face_left back_face_left front_face_right back_face_right
  front_last back_zero sum_split)

private theorem face_apply_comp (S : SSet.{w}) {a b c : ℕ}
    (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌) (x : S _⦋c⦌) :
    S.map f.op (S.map g.op x) = S.map (f ≫ g).op x := by
  rw [op_comp, S.map_comp]
  rfl

private theorem aw_component_boundary (S : SSet.{w}) (p q : ℕ)
    (s : S _⦋p+q+1⦌) :
    ((normalized S).d (p+1) p).hom (chainClass S (front S s (p+1) (by omega))) ⊗ₜ[F₂]
        chainClass S (back S s (p+1) q (by omega)) +
      chainClass S (front S s p (by omega)) ⊗ₜ[F₂]
        ((normalized S).d (q+1) q).hom (chainClass S (back S s p (q+1) (by omega))) =
      ∑ j : Fin (p+q+2),
        chainClass S (front S (S.δ j s) p (by omega)) ⊗ₜ[F₂]
          chainClass S (back S (S.δ j s) p q rfl) := by
  rw [class_boundary, class_boundary, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  rw [Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := q+1), sum_split]
  simp only [front, back, SimplicialObject.δ, face_apply_comp,
    front_face_left, back_face_left, front_face_right, back_face_right, front_last, back_zero]
  rw [add_assoc, ← add_assoc _ _ (∑ _, _), ZModModule.add_self, zero_add]

theorem higherDiagonal_zero_chain (S : SSet.{w}) (n : ℕ) :
    (totalBoundary S n).comp (higherDiagonal 0 S (n+1)) =
      (higherDiagonal 0 S n).comp ((normalized S).d (n+1) n).hom := by
  apply class_ext S (n+1)
  intro s
  funext j
  rcases j with ⟨⟨p,q⟩,h⟩
  dsimp at h
  subst n
  let leftSplit : Split (p+q+1) := ⟨(p+1,q), by omega⟩
  let rightSplit : Split (p+q+1) := ⟨(p,q+1), by omega⟩
  change
    (((normalized S).d (p+1) p).hom.rTensor (C S q))
      (higherDiagonal 0 S (p+q+1) (chainClass S s) leftSplit) +
    (((normalized S).d (q+1) q).hom.lTensor (C S p))
      (higherDiagonal 0 S (p+q+1) (chainClass S s) rightSplit) =
    higherDiagonal 0 S (p+q) (((normalized S).d (p+q+1) (p+q)).hom (chainClass S s))
      ⟨(p,q), rfl⟩
  rw [class_boundary, map_sum]
  have haw := higherDiagonal_zero_isAlexanderWhitney.{w}
  unfold IsAlexanderWhitney at haw
  simp only [Finset.sum_apply, haw, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  exact aw_component_boundary S p q s

/-- A pivot has unchanged parity before it and reversed parity after it. -/
private def IsPivot {m : ℕ} (b : Fin m → Bool) (k : Fin m) : Prop :=
  (∀ j, j < k → b j = false) ∧ (∀ j, k < j → b j = true)

private theorem pivot_zero {m : ℕ} (b : Fin (m+1) → Bool) :
    IsPivot b 0 ↔ ∀ j : Fin m, b j.succ = true := by
  constructor
  · intro h j
    exact h.2 _ (Fin.succ_pos j)
  · intro h
    constructor
    · intro j hj
      exact ((Fin.not_lt_zero _) hj).elim
    · intro j
      exact Fin.cases (motive := fun j => 0 < j → b j = true)
        (fun hj => ((lt_irrefl _) hj).elim) (fun t _ => h t) j

private theorem pivot_succ {m : ℕ} (b : Fin (m+1) → Bool) (k : Fin m) :
    IsPivot b k.succ ↔ b 0 = false ∧ IsPivot (fun j => b j.succ) k := by
  constructor
  · intro h
    exact ⟨h.1 _ (Fin.succ_pos k),
      fun j hj => h.1 _ (Fin.succ_lt_succ_iff.mpr hj),
      fun j hj => h.2 _ (Fin.succ_lt_succ_iff.mpr hj)⟩
  · rintro ⟨h0, hl, hr⟩
    constructor
    · intro j
      refine Fin.cases (fun _ => h0) (fun l h => hl l (Fin.succ_lt_succ_iff.mp h)) j
    · intro j
      refine Fin.cases (fun h => ((Fin.not_lt_zero _) h).elim)
        (fun l h => hr l (Fin.succ_lt_succ_iff.mp h)) j

open Classical in
/-- Modulo two the number of admissible pivot positions is the sum of the
indicators of the two constant parity patterns. -/
private theorem sum_pivot (m : ℕ) (b : Fin m → Bool) :
    (∑ k, if IsPivot b k then (1 : F₂) else 0) =
      (if ∀ j, b j = false then 1 else 0) + (if ∀ j, b j = true then 1 else 0) := by
  classical
  induction m with
  | zero => simp [ZModModule.add_self (1 : F₂)]
  | succ m ih =>
    have hall (v : Bool) : (∀ j, b j = v) ↔ b 0 = v ∧ ∀ j : Fin m, b j.succ = v := by
      exact ⟨fun h => ⟨h 0, fun j => h j.succ⟩, fun ⟨h0, hs⟩ j => Fin.cases h0 hs j⟩
    rw [Fin.sum_univ_succ]
    simp only [pivot_zero, pivot_succ, hall]
    cases h0 : b 0 with
    | false =>
      simp only [Bool.false_eq_true, false_and, true_and, ite_false, add_zero]
      rw [ih (fun j => b j.succ)]
      rw [add_left_comm, ZModModule.add_self, add_zero]
    | true =>
      simp

/-- Removing a vertex from the indexing set changes the rank of exactly
the vertices that occur after it. -/
private theorem rank_erase {n : ℕ} (V : Finset (Fin (n+1))) {k u : Fin (n+1)}
    (hk : k ∈ V) :
    ((V.erase k).filter (· < u)).card =
      (V.filter (· < u)).card - if k < u then 1 else 0 := by
  rw [show (V.erase k).filter (· < u) = (V.filter (· < u)).erase k from by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto]
  by_cases hku : k < u
  · rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hk, hku⟩), ite_eq_left hku]
  · have hnot : k ∉ V.filter (· < u) := fun h => hku (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hnot, ite_eq_right hku, Nat.sub_zero]

private theorem evenDeletions_erase_lt {n : ℕ} (V : Finset (Fin (n+1)))
    {k u : Fin (n+1)} (hk : k ∈ V) (hu : u ∈ V) (h : k < u) :
    u ∈ evenDeletions (V.erase k) ↔ u ∉ evenDeletions V := by
  have hpos : 0 < (V.filter (· < u)).card :=
    Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk,h⟩⟩
  simp only [evenDeletions, Finset.mem_filter, Finset.mem_erase, hu, and_true,
    true_and, rank_erase V hk, ite_eq_left h]
  omega

private theorem evenDeletions_erase_gt {n : ℕ} (V : Finset (Fin (n+1)))
    {k u : Fin (n+1)} (hk : k ∈ V) (h : u < k) :
    u ∈ evenDeletions (V.erase k) ↔ u ∈ evenDeletions V := by
  simp [evenDeletions, Finset.mem_erase, ne_of_lt h, rank_erase V hk,
    not_lt_of_ge h.le]

/-- Degree-zero simplices satisfy the full positive-resolution-degree identity. -/
theorem higherDiagonal_boundary_vertex (i : ℕ) (S : SSet.{w}) :
    differential (higherDiagonal (i+1)) S 0 = normOperation (higherDiagonal i) S 0 := by
  apply class_ext S 0
  intro s
  change totalBoundary S (0+i) (higherDiagonal (i+1) S 0 (chainClass S s)) =
    norm S (0+i) (higherDiagonal i S 0 (chainClass S s))
  rw [higherDiagonal_above S s (Nat.zero_lt_succ _), map_zero]
  cases i with
  | zero =>
    funext j
    have hj := j.property
    have he : j = ⟨(0,0), rfl⟩ := by
      apply Subtype.ext
      change j.val = (0,0)
      exact Prod.ext (by omega) (by omega)
    subst j
    change 0 = higherDiagonal 0 S 0 (chainClass S s) ⟨(0,0),rfl⟩ +
      (TensorProduct.comm F₂ (C S 0) (C S 0))
        (higherDiagonal 0 S 0 (chainClass S s) ⟨(0,0),rfl⟩)
    rw [higherDiagonal_top, TensorProduct.comm_tmul, ZModModule.add_self]
  | succ i => rw [higherDiagonal_above S s (Nat.zero_lt_succ _), map_zero]

/-- The normalized chains on a representable simplex contract onto a copy of
the coefficients in degree zero, via the extra degeneracy at its first vertex. -/
def standardSimplexContraction (n : ℕ) :
    HomotopyEquiv (normalized (Δ[n] : SSet.{w}))
      ((ChainComplex.single₀ (ModuleCat.{w} F₂)).obj
        ((P202Specs.SingularChains.finsuppFunctor F₂ F₂).obj
          (CategoryTheory.Limits.terminal (Type w)))) := by
  let h₁ : HomotopyEquiv (normalized (Δ[n] : SSet.{w})) (raw (Δ[n] : SSet.{w})) :=
    homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
  let ed := SSet.Augmented.StandardSimplex.extraDegeneracy.{w} ⦋n⦌
  let h₂ := (ed.map (P202Specs.SingularChains.finsuppFunctor F₂ F₂)).homotopyEquiv
  exact h₁.trans h₂

private theorem swap_tensor (S : SSet.{w}) {n : ℕ} (x : Total S n)
    (j : Split n) :
    swap S n x j =
      TensorProduct.comm F₂ (C S j.val.2) (C S j.val.1)
        (x ⟨(j.val.2, j.val.1), by have := j.property; omega⟩) := rfl

theorem swap_involutive (S : SSet.{w}) (n : ℕ) :
    (swap S n).comp (swap S n) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext j
  change swap S n (swap S n x) j = x j
  rw [swap_tensor, swap_tensor]
  exact TensorProduct.inductionOn (x j) (fun _ _ => rfl) (by intros; simp [*])

private theorem commute_leftTensor {A B D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module F₂ A] [Module F₂ B] [Module F₂ D] (d : A →ₗ[F₂] B) (x : D ⊗[F₂] A) :
    d.rTensor D (TensorProduct.comm F₂ D A x) =
      TensorProduct.comm F₂ D B (d.lTensor D x) := by
  refine TensorProduct.inductionOn x (fun _ _ => rfl) ?_
  intro x y hx hy
  simp only [map_add, hx, hy]

private theorem commute_rightTensor {A B D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module F₂ A] [Module F₂ B] [Module F₂ D] (d : A →ₗ[F₂] B) (x : A ⊗[F₂] D) :
    d.lTensor D (TensorProduct.comm F₂ A D x) =
      TensorProduct.comm F₂ B D (d.rTensor D x) := by
  refine TensorProduct.inductionOn x (fun _ _ => rfl) ?_
  intro x y hx hy
  simp only [map_add, hx, hy]

theorem swap_boundary (S : SSet.{w}) (n : ℕ) :
    (totalBoundary S n).comp (swap S (n+1)) = (swap S n).comp (totalBoundary S n) := by
  apply LinearMap.ext
  intro x
  funext j
  simp only [LinearMap.comp_apply, swap_tensor]
  change _ = TensorProduct.comm F₂ _ _ (totalBoundary S n x
    ⟨(j.val.2,j.val.1), by have := j.property; omega⟩)
  simp only [totalBoundary, LinearMap.coe_mk, AddHom.coe_mk, swap_tensor,
    commute_leftTensor, commute_rightTensor, map_add]
  exact add_comm _ _

theorem norm_squared (S : SSet.{w}) (n : ℕ) :
    (norm S n).comp (norm S n) = 0 := by
  have hs := swap_involutive S n
  simp only [Specs.norm, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_id,
    LinearMap.id_comp, hs]
  let a : Total S n →ₗ[F₂] Total S n := LinearMap.id
  let b := swap S n
  change a + b + (b + a) = 0
  calc
    a + b + (b + a) = (a + a) + (b + b) := by abel
    _ = 0 := by rw [ZModModule.add_self, ZModModule.add_self, zero_add]

open Classical in
/-- For a disjoint pair of output deletion sets, the coefficient of the
tensor boundary is obtained by summing over the possible deleted pivots.
Only the two parity partitions have odd coefficient. -/
private theorem disjoint_coefficient {n : ℕ} (V L : Finset (Fin (n+1))) (hL : L ⊆ V) :
    (∑ k : V, if ∀ u : V, u ≠ k →
      (u.val ∈ L ↔ u.val ∈ evenDeletions (V.erase k.val)) then (1 : F₂) else 0) =
      (if L = evenDeletions V then 1 else 0) +
      (if L = V \ evenDeletions V then 1 else 0) := by
  classical
  let e := V.orderIsoOfFin rfl
  let b : Fin V.card → Bool := fun j =>
    decide (¬ ((e j).val ∈ L ↔ (e j).val ∈ evenDeletions V))
  have hfalse (j : Fin V.card) :
      b j = false ↔ ((e j).val ∈ L ↔ (e j).val ∈ evenDeletions V) := by simp [b]
  have htrue (j : Fin V.card) :
      b j = true ↔ ((e j).val ∈ L ↔ (e j).val ∉ evenDeletions V) := by
    simp only [b, decide_eq_true_eq]
    tauto
  have hp (j : Fin V.card) :
      (∀ u : V, u ≠ e j → (u.val ∈ L ↔ u.val ∈ evenDeletions (V.erase (e j).val))) ↔
        IsPivot b j := by
    constructor
    · intro h
      constructor
      · intro k hk
        have hk' : (e k).val < (e j).val := e.strictMono hk
        rw [hfalse, ← evenDeletions_erase_gt V (e j).property hk']
        exact h (e k) (fun he => (ne_of_lt hk) (e.injective he))
      · intro k hk
        have hk' : (e j).val < (e k).val := e.strictMono hk
        rw [htrue, ← evenDeletions_erase_lt V (e j).property (e k).property hk']
        exact h (e k) (fun he => (ne_of_gt hk) (e.injective he))
    · intro h u hu
      obtain ⟨k, rfl⟩ := e.surjective u
      rcases lt_or_gt_of_ne (fun he => hu (congrArg e he)) with hk | hk
      · rw [evenDeletions_erase_gt V (e j).property (e.strictMono hk)]
        exact (hfalse k).mp (h.1 k hk)
      · rw [evenDeletions_erase_lt V (e j).property (e k).property (e.strictMono hk)]
        exact (htrue k).mp (h.2 k hk)
  have hsub : evenDeletions V ⊆ V := Finset.filter_subset _ _
  have allFalse : (∀ j, b j = false) ↔ L = evenDeletions V := by
    simp only [hfalse]
    constructor
    · intro h
      ext u
      by_cases hu : u ∈ V
      · obtain ⟨k, hk⟩ := e.surjective ⟨u,hu⟩
        simpa [hk] using h k
      · exact iff_of_false (fun hm => hu (hL hm)) (fun hm => hu (hsub hm))
    · intro h j
      rw [h]
  have allTrue : (∀ j, b j = true) ↔ L = V \ evenDeletions V := by
    simp only [htrue]
    constructor
    · intro h
      ext u
      simp only [Finset.mem_sdiff]
      by_cases hu : u ∈ V
      · obtain ⟨k, hk⟩ := e.surjective ⟨u,hu⟩
        simpa [hk, hu] using h k
      · exact iff_of_false (fun hm => hu (hL hm)) (fun hm => hu hm.1)
    · intro h j
      rw [h, Finset.mem_sdiff, and_iff_right (e j).property]
  calc
    _ = (∑ j : Fin V.card, if IsPivot b j then (1 : F₂) else 0) := by
      symm
      apply Fintype.sum_equiv e.toEquiv
      intro j
      simp only [OrderIso.coe_toEquiv, hp]
    _ = _ := by simpa only [allFalse, allTrue] using sum_pivot V.card b

/-- With a vertex deleted in both tensor factors, lifting the remaining
deletion labels across that face preserves their parity. -/
private theorem evenDeletions_lift_face {n : ℕ} (a : Fin (n+2)) (U : Finset (Fin (n+1)))
    (u : Fin (n+1)) :
    a.succAbove u ∈ evenDeletions (insert a (U.map a.succAboveEmb)) ↔
      u ∈ evenDeletions U := by
  have hm : (U.map a.succAboveEmb).filter (· < a.succAbove u) =
      (U.filter (· < u)).map a.succAboveEmb := by
    rw [Finset.filter_map]
    congr 1
    ext x
    simp [Fin.succAbove_lt_succAbove_iff]
  have hnot : a ∉ (U.filter (· < u)).map a.succAboveEmb := by
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h
    exact Fin.succAbove_ne a x hx
  have hmem : a.succAbove u ∈ insert a (U.map a.succAboveEmb) ↔ u ∈ U := by
    simp [Fin.succAbove_ne]
  simp only [evenDeletions, Finset.mem_filter, hmem]
  by_cases h : u.castSucc < a
  · have ha : ¬a < a.succAbove u := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; exact not_lt_of_gt h
    rw [Finset.filter_insert, ite_eq_right ha, hm, Finset.card_map,
      Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]
  · have ha : a ≤ u.castSucc := le_of_not_gt h
    have ha' : a < a.succAbove u := by
      rw [Fin.succAbove_of_le_castSucc _ _ ha]
      exact lt_of_le_of_lt ha (Fin.lt_def.mpr (by simp))
    rw [Finset.filter_insert, ite_eq_left ha', hm, Finset.card_insert_of_notMem hnot,
      Finset.card_map, Fin.succAbove_of_le_castSucc _ _ ha, Fin.val_succ]
    have e : u.val + 1 + ((U.filter (· < u)).card + 1) + 1 =
        u.val + (U.filter (· < u)).card + 1 + 2 := by omega
    rw [e, Nat.add_mod_right]

private theorem restrict_face (S : SSet.{w}) {n p : ℕ} (s : S _⦋n+1⦌)
    (a : Fin (n+2)) (A : Finset (Fin (n+1))) (h : A.card = p+1) :
    restrict S (S.δ a s) A h =
      restrict S s (A.map a.succAboveEmb) (by simpa using h) := by
  unfold restrict
  let f : ⦋p⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (A.orderEmbOfFin h).toOrderHom
  change S.map f.op (S.map (SimplexCategory.δ a).op s) = _
  rw [face_apply_comp]
  apply congrArg (fun (g : ⦋p⦌ ⟶ ⦋n+1⦌) => S.map g.op s)
  apply SimplexCategory.Hom.ext
  let k := (A.orderEmbOfFin h).trans (Fin.succAboveOrderEmb a)
  have he := Finset.orderEmbOfFin_unique' (s := A.map a.succAboveEmb)
    (by simpa using h) (f := k) (fun x => Finset.mem_map.mpr
      ⟨A.orderEmbOfFin h x, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)
  exact congrArg OrderEmbedding.toOrderHom he

private theorem higherDiagonal_eq_zero (S : SSet.{w}) {i n : ℕ} (h : n < i) :
    higherDiagonal i S n = 0 := by
  apply class_ext S n
  intro s
  exact higherDiagonal_above S s h

private theorem norm_top (S : SSet.{w}) (n : ℕ) :
    normOperation (higherDiagonal n) S n = 0 := by
  apply class_ext S n
  intro s
  funext j
  change higherDiagonal n S n (chainClass S s) j +
    swap S (n+n) (higherDiagonal n S n (chainClass S s)) j = 0
  rw [swap_tensor]
  by_cases h : j.val = (n,n)
  · have h' : j = ⟨(n,n), rfl⟩ := Subtype.ext h
    subst j
    rw [higherDiagonal_top, TensorProduct.comm_tmul, ZModModule.add_self]
  · have h' : (j.val.2, j.val.1) ≠ (n,n) := fun he =>
      h (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))
    rw [higherDiagonal_top_other S s _ h, higherDiagonal_top_other S s _ h', map_zero, add_zero]

private theorem zero_transport (S : SSet.{w}) {n a b : ℕ} (h : a = b) :
    cast (congrArg (fun k => C S n →ₗ[F₂] Total S k) h) (0 : C S n →ₗ[F₂] Total S a) = 0 := by
  subst b
  rfl

/-- The differential identity holds whenever the resolution degree is at or
above the simplex dimension, where only the symmetric top tensor can survive. -/
theorem higherDiagonal_boundary_of_le (i n : ℕ) (S : SSet.{w}) (hin : n ≤ i) :
    differential (higherDiagonal (i+1)) S n = normOperation (higherDiagonal i) S n := by
  cases n with
  | zero => exact higherDiagonal_boundary_vertex i S
  | succ n =>
    have hl : differential (higherDiagonal (i+1)) S (n+1) = 0 := by
      simp only [differential, higherDiagonal_eq_zero S (show n+1 < i+1 by omega),
        higherDiagonal_eq_zero S (show n < i+1 by omega), LinearMap.comp_zero]
      have e : n+(i+1) = n+1+i := by omega
      rw [zero_transport S (n := n) e, LinearMap.zero_comp, add_zero]
    rw [hl]
    rcases eq_or_lt_of_le hin with rfl | hi
    · exact (norm_top S (n+1)).symm
    · simp [normOperation, higherDiagonal_eq_zero S hi]

namespace Model

open P202.EZTensorHomotopy P202.EZTensorHomotopy.VertexModel

abbrev simplex (p : ℕ) : SSet.{w} := Δ[p]

/-- Change coordinates from the representable's simplices to monotone
vertex maps in the ordered vertex model. -/
private def coordinates (p n : ℕ) : (raw (simplex.{w} p)).X n ≃ₗ[F₂]
    VertexModel.Chains F₂ p n :=
  Finsupp.domLCongr (SSet.stdSimplex.objEquiv (n := ⦋p⦌) (m := op ⦋n⦌))

private theorem coordinates_single {p n : ℕ} (s : simplex.{w} p _⦋n⦌) (r : F₂) :
    coordinates p n (Finsupp.single s r) = Finsupp.single (SSet.stdSimplex.objEquiv s) r :=
  Finsupp.domLCongr_single (R := F₂) _ s r

private theorem coordinates_boundary (p n : ℕ) :
    (coordinates.{w} p n).toLinearMap.comp ((raw (simplex p)).d (n+1) n).hom =
      (VertexModel.boundary F₂ p n).comp (coordinates p (n+1)).toLinearMap := by
  let S := simplex.{w} p
  apply Finsupp.lhom_ext
  intro s r
  change coordinates p n (((AlternatingFaceMapComplex.obj (freeChains S)).d (n+1) n).hom
    (Finsupp.single s r)) = VertexModel.boundary F₂ p n (coordinates p (n+1) (Finsupp.single s r))
  rw [AlternatingFaceMapComplex.obj_d_eq]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
  rw [coordinates_single, VertexModel.boundary_single]
  apply Finset.sum_congr rfl
  intro j _
  change coordinates p n
    ((-1 : ℤ)^j.val • Finsupp.mapDomain (S.δ j) (Finsupp.single s r)) = _
  rw [map_zsmul, Finsupp.mapDomain_single, coordinates_single]
  rfl

private def embed (p n : ℕ) : C (simplex.{w} p) n →ₗ[F₂] VertexModel.Chains F₂ p n :=
  (coordinates p n).toLinearMap.comp ((inclusion (simplex p)).f n).hom

private def project (p n : ℕ) : VertexModel.Chains F₂ p n →ₗ[F₂] C (simplex.{w} p) n :=
  ((projection (simplex p)).f n).hom.comp (coordinates p n).symm.toLinearMap

private theorem project_embed (p n : ℕ) :
    (project.{w} p n).comp (embed p n) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change (projection (simplex p)).f n
    ((coordinates p n).symm (coordinates p n ((inclusion (simplex p)).f n x))) = x
  rw [LinearEquiv.symm_apply_apply]
  have h := congrArg (fun g => g.f n)
    (splitMonoInclusionOfMooreComplexMap (freeChains (simplex p))).id
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x

private theorem embed_boundary (p n : ℕ) :
    (VertexModel.boundary F₂ p n).comp (embed.{w} p (n+1)) =
      (embed p n).comp ((normalized (simplex p)).d (n+1) n).hom := by
  unfold embed
  rw [← LinearMap.comp_assoc, ← coordinates_boundary, LinearMap.comp_assoc, LinearMap.comp_assoc]
  congr 1
  exact congrArg ModuleCat.Hom.hom ((inclusion (simplex p)).comm (n+1) n)

private theorem project_boundary (p n : ℕ) :
    ((normalized (simplex.{w} p)).d (n+1) n).hom.comp (project p (n+1)) =
      (project p n).comp (VertexModel.boundary F₂ p n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (coordinates p (n+1)).surjective x
  change ((normalized (simplex p)).d (n+1) n).hom
    (((projection (simplex p)).f (n+1)).hom ((coordinates p (n+1)).symm (coordinates p (n+1) y))) =
    ((projection (simplex p)).f n).hom ((coordinates p n).symm
      (VertexModel.boundary F₂ p n (coordinates p (n+1) y)))
  rw [LinearEquiv.symm_apply_apply, ← show
    (coordinates p n) (((raw (simplex p)).d (n+1) n).hom y) =
      VertexModel.boundary F₂ p n (coordinates p (n+1) y)
    from LinearMap.congr_fun (coordinates_boundary p n) y, LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((projection (simplex p)).comm (n+1) n)) y

private def tensorEmbed (p n : ℕ) :
    Total (simplex.{w} p) n →ₗ[F₂] TensorModel.Total F₂ p p n where
  toFun x j := TensorProduct.map (embed p j.val.1) (embed p j.val.2) (x j)
  map_add' x y := by funext j; exact map_add _ _ _
  map_smul' r x := by
    funext j
    exact map_smul (TensorProduct.map (embed p j.val.1) (embed p j.val.2)) r (x j)

private def tensorProject (p n : ℕ) :
    TensorModel.Total F₂ p p n →ₗ[F₂] Total (simplex.{w} p) n where
  toFun x j := TensorProduct.map (project p j.val.1) (project p j.val.2) (x j)
  map_add' x y := by funext j; exact map_add _ _ _
  map_smul' r x := by
    funext j
    exact map_smul (TensorProduct.map (project p j.val.1) (project p j.val.2)) r (x j)

private theorem tensorProject_embed (p n : ℕ) (x : Total (simplex.{w} p) n) :
    tensorProject p n (tensorEmbed p n x) = x := by
  funext j
  simp only [tensorProject, tensorEmbed, LinearMap.coe_mk, AddHom.coe_mk,
    TensorProduct.map_map, project_embed, TensorProduct.map_id, LinearMap.id_apply]

private theorem tensorEmbed_boundary (p n : ℕ) (x : Total (simplex.{w} p) (n+1)) :
    TensorModel.boundary F₂ p p n (tensorEmbed p (n+1) x) =
      tensorEmbed p n (totalBoundary (simplex p) n x) := by
  funext j
  simp only [tensorEmbed, Total, totalBoundary, TensorModel.boundary_apply,
    LinearMap.rTensor, LinearMap.lTensor, LinearMap.coe_mk, AddHom.coe_mk,
    sign_smul, map_add, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp,
    embed_boundary]

private theorem tensorProject_boundary (p n : ℕ) (x : TensorModel.Total F₂ p p (n+1)) :
    totalBoundary (simplex.{w} p) n (tensorProject p (n+1) x) =
      tensorProject p n (TensorModel.boundary F₂ p p n x) := by
  funext j
  simp only [tensorProject, Total, totalBoundary, TensorModel.boundary_apply,
    LinearMap.rTensor, LinearMap.lTensor, LinearMap.coe_mk, AddHom.coe_mk,
    sign_smul, map_add, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp,
    project_boundary]

/-- Positive-degree cycles in the normalized tensor on a standard simplex
have fillers obtained by projecting the ordered vertex contraction. -/
theorem tensor_fill (p n : ℕ) (x : Total (simplex.{w} p) (n+1))
    (hx : totalBoundary (simplex p) n x = 0) :
    ∃ y, totalBoundary (simplex p) (n+1) y = x := by
  have hCycle := tensorEmbed_boundary p n x
  rw [hx, map_zero] at hCycle
  refine ⟨tensorProject p (n+2) (TensorModel.cone F₂ p p (n+1) (tensorEmbed p (n+1) x)), ?_⟩
  rw [tensorProject_boundary, TensorModel.fill_cycle F₂ p p n _ hCycle, tensorProject_embed]

end Model

theorem totalMap_composition {S T U : SSet.{w}} (f : S ⟶ T) (g : T ⟶ U)
    (n : ℕ) (x : Total S n) :
    totalMap g n (totalMap f n x) = totalMap (f ≫ g) n x := by
  have h (j : ℕ) :
      ((normalizedMap g).f j).hom.comp ((normalizedMap f).f j).hom =
        ((normalizedMap (f ≫ g)).f j).hom := by
    have h' : freeMap (f ≫ g) = freeMap f ≫ freeMap g :=
      Functor.whiskerRight_comp f g _
    change ModuleCat.Hom.hom (((normalizedMap f) ≫ (normalizedMap g)).f j) = _
    rw [show normalizedMap (f ≫ g) = normalizedMap f ≫ normalizedMap g from by
      change (normalizedMooreComplex _).map (freeMap (f ≫ g)) = _
      rw [h', Functor.map_comp]]
  funext j
  simp only [totalMap, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_map, h]

theorem totalMap_boundary {S T : SSet.{w}} (f : S ⟶ T) (n : ℕ) :
    (totalBoundary T n).comp (totalMap f (n+1)) =
      (totalMap f n).comp (totalBoundary S n) := by
  apply LinearMap.ext
  intro x
  funext j
  have h k :
      ((normalized T).d (k+1) k).hom.comp ((normalizedMap f).f (k+1)).hom =
        ((normalizedMap f).f k).hom.comp ((normalized S).d (k+1) k).hom :=
    congrArg ModuleCat.Hom.hom ((normalizedMap f).comm (k+1) k)
  simp only [LinearMap.comp_apply, totalMap, totalBoundary,
    LinearMap.rTensor, LinearMap.lTensor, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, h]

namespace Model

def universal (n : ℕ) : simplex.{w} n _⦋n⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)

/-- Transport a fixed value on the universal simplex to every simplex
and extend linearly on the unnormalized source. -/
def extendRaw {n m : ℕ} (z : Total (simplex.{w} n) m) (S : SSet.{w}) :
    (raw S).X n →ₗ[F₂] Total S m :=
  Finsupp.lsum F₂ (fun s => LinearMap.toSpanSingleton F₂ _ (totalMap (SSet.yonedaEquiv.symm s) m z))

theorem extendRaw_single {n m : ℕ} (z : Total (simplex.{w} n) m)
    (S : SSet.{w}) (s : S _⦋n⦌) (r : F₂) :
    extendRaw z S (Finsupp.single s r) = r • totalMap (SSet.yonedaEquiv.symm s) m z := by
  change Finsupp.lsum F₂ _ (Finsupp.single s r) = _
  rw [Finsupp.lsum_single]
  rfl

theorem determined_by_universal {i : ℕ} {D E : Operation.{w} i}
    (hD : Natural D) (hE : Natural E)
    (h : ∀ n, D (simplex n) n (chainClass (simplex n) (universal n)) =
      E (simplex n) n (chainClass (simplex n) (universal n))) :
    ∀ S n, D S n = E S n := by
  intro S n
  apply class_ext S n
  intro s
  let f : simplex n ⟶ S := SSet.yonedaEquiv.symm s
  have hs : f.app (op ⦋n⦌) (universal n) = s := by
    change SSet.yonedaEquiv f = _
    exact SSet.yonedaEquiv.apply_symm_apply s
  have hc : (normalizedMap f).f n (chainClass (simplex n) (universal n)) = chainClass S s := by
    rw [normalizedMap_class, hs]
  rw [← hc, ← hD f, ← hE f, h n]

/-- A model value gives a natural operation after restriction to normalized
Moore chains. This construction uses no compatibility assumptions on the value. -/
def extend (i : ℕ) (z : ∀ n, Total (simplex.{w} n) (n+i)) : Operation.{w} i :=
  fun S n => (extendRaw (z n) S).comp ((inclusion S).f n).hom

theorem extend_natural (i : ℕ) (z : ∀ n, Total (simplex.{w} n) (n+i)) :
    Natural (extend i z) := by
  intro S T f n x
  have hincl := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (congrArg (fun g => g.f n)
      ((inclusionOfMooreComplex _).naturality (freeMap f)))) x
  change (inclusion T).f n ((normalizedMap f).f n x) =
    Finsupp.mapDomain (f.app (op ⦋n⦌)) ((inclusion S).f n x) at hincl
  change totalMap f (n+i) (extendRaw (z n) S ((inclusion S).f n x)) =
    extendRaw (z n) T ((inclusion T).f n ((normalizedMap f).f n x))
  rw [hincl]
  have e : (totalMap f (n+i)).comp (extendRaw (z n) S) =
      (extendRaw (z n) T).comp (Finsupp.lmapDomain F₂ F₂ (f.app (op ⦋n⦌))) := by
    apply Finsupp.lhom_ext
    intro s r
    change totalMap f (n+i) (extendRaw (z n) S (Finsupp.single s r)) =
      extendRaw (z n) T (Finsupp.mapDomain (f.app (op ⦋n⦌)) (Finsupp.single s r))
    rw [Finsupp.mapDomain_single, extendRaw_single, extendRaw_single, map_smul,
      totalMap_composition, SSet.yonedaEquiv_symm_comp]
  exact LinearMap.congr_fun e ((inclusion S).f n x)

end Model

theorem swap_natural {S T : SSet.{w}} (f : S ⟶ T) (n : ℕ) :
    (swap T n).comp (totalMap f n) = (totalMap f n).comp (swap S n) := by
  apply LinearMap.ext
  intro x
  funext j
  simp only [LinearMap.comp_apply, swap_tensor, totalMap, LinearMap.coe_mk, AddHom.coe_mk]
  generalize x ⟨(j.val.2,j.val.1), by have := j.property; omega⟩ = y
  induction y using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem normalized_d_squared (S : SSet.{w}) (n : ℕ) :
    ((normalized S).d (n+1) n).hom.comp ((normalized S).d (n+2) (n+1)).hom = 0 :=
  congrArg ModuleCat.Hom.hom ((normalized S).d_comp_d (n+2) (n+1) n)

theorem totalBoundary_squared (S : SSet.{w}) (n : ℕ) :
    (totalBoundary S n).comp (totalBoundary S (n+1)) = 0 := by
  apply LinearMap.ext
  intro x
  funext j
  simp only [LinearMap.comp_apply, totalBoundary, LinearMap.rTensor, LinearMap.lTensor,
    LinearMap.coe_mk, AddHom.coe_mk, map_add, TensorProduct.map_map, LinearMap.id_comp,
    LinearMap.comp_id, normalized_d_squared, TensorProduct.map_zero_left,
    TensorProduct.map_zero_right, LinearMap.zero_apply, zero_add, add_zero, Pi.zero_apply]
  exact ZModModule.add_self _


namespace Model

private abbrev rawMap {S T : SSet.{w}} (f : S ⟶ T) :=
  (alternatingFaceMapComplex _).map (freeMap f)

private abbrev rawBoundary (S : SSet.{w}) (n : ℕ) := ((raw S).d (n+1) n).hom

private theorem rawMap_single {S T : SSet.{w}} (f : S ⟶ T) {n : ℕ}
    (s : S _⦋n⦌) (r : F₂) :
    ((rawMap f).f n).hom (Finsupp.single s r) = Finsupp.single (f.app (op ⦋n⦌) s) r :=
  Finsupp.mapDomain_single

private theorem rawBoundary_natural {S T : SSet.{w}} (f : S ⟶ T) (n : ℕ) :
    (rawBoundary T n).comp ((rawMap f).f (n+1)).hom =
      ((rawMap f).f n).hom.comp (rawBoundary S n) :=
  congrArg ModuleCat.Hom.hom ((rawMap f).comm (n+1) n)

private theorem extendRaw_natural {n m : ℕ} (z : Total (simplex.{w} n) m)
    {S T : SSet.{w}} (f : S ⟶ T) :
    (totalMap f m).comp (extendRaw z S) =
      (extendRaw z T).comp ((rawMap f).f n).hom := by
  apply Finsupp.lhom_ext
  intro s r
  change totalMap f m (extendRaw z S (Finsupp.single s r)) =
    extendRaw z T (((rawMap f).f n).hom (Finsupp.single s r))
  rw [rawMap_single, extendRaw_single, extendRaw_single, map_smul,
    totalMap_composition, SSet.yonedaEquiv_symm_comp]

private def rawUniversal (n : ℕ) : (raw (simplex.{w} n)).X n :=
  Finsupp.single (universal n) (1 : F₂)

private theorem rawMap_universal {S : SSet.{w}} {n : ℕ} (s : S _⦋n⦌) :
    ((rawMap (SSet.yonedaEquiv.symm s)).f n).hom (rawUniversal n) = Finsupp.single s 1 := by
  rw [rawUniversal, rawMap_single]
  congr 1
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm s) = s
  exact SSet.yonedaEquiv.apply_symm_apply s

private theorem totalMap_id (S : SSet.{w}) (n : ℕ) (x : Total S n) :
    totalMap (𝟙 S) n x = x := by
  have hi : freeMap (𝟙 S) = 𝟙 (freeChains S) := Functor.whiskerRight_id _
  have h : normalizedMap (𝟙 S) = 𝟙 (normalized S) := by
    change (normalizedMooreComplex _).map (freeMap (𝟙 S)) = _
    rw [hi, (normalizedMooreComplex _).map_id]
  funext j
  simp only [totalMap, LinearMap.coe_mk, AddHom.coe_mk, h, HomologicalComplex.id_f,
    ModuleCat.hom_id, TensorProduct.map_id, LinearMap.id_apply]

private theorem extendRaw_universal {n m : ℕ} (z : Total (simplex.{w} n) m) :
    extendRaw z (simplex n) (rawUniversal n) = z := by
  rw [rawUniversal, extendRaw_single, one_smul]
  have h : SSet.yonedaEquiv.symm (universal.{w} n) = 𝟙 (simplex n) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← SSet.stdSimplex.map_id]
    exact (SSet.yonedaEquiv_map (𝟙 ⦋n⦌)).symm
  rw [h, totalMap_id]

/-- A map from the free simplex module is determined by its value on the
universal generator, uniformly in the target simplicial set. -/
private theorem raw_ext {n m : ℕ}
    {F G : ∀ S : SSet.{w}, (raw S).X n →ₗ[F₂] Total S m}
    (hF : ∀ {S T : SSet.{w}} (f : S ⟶ T),
      (totalMap f m).comp (F S) = (F T).comp ((rawMap f).f n).hom)
    (hG : ∀ {S T : SSet.{w}} (f : S ⟶ T),
      (totalMap f m).comp (G S) = (G T).comp ((rawMap f).f n).hom)
    (h : F (simplex n) (rawUniversal n) = G (simplex n) (rawUniversal n))
    (S : SSet.{w}) : F S = G S := by
  apply (Finsupp.basisSingleOne : Module.Basis _ F₂ (S _⦋n⦌ →₀ F₂)).ext
  intro s
  let f : simplex n ⟶ S := SSet.yonedaEquiv.symm s
  have hf := LinearMap.congr_fun (hF f) (rawUniversal n)
  have hg := LinearMap.congr_fun (hG f) (rawUniversal n)
  change totalMap f m (F _ (rawUniversal n)) = F S (((rawMap f).f n).hom (rawUniversal n)) at hf
  change totalMap f m (G _ (rawUniversal n)) = G S (((rawMap f).f n).hom (rawUniversal n)) at hg
  rw [rawMap_universal s] at hf hg
  change F S (Finsupp.single s 1) = G S (Finsupp.single s 1)
  rw [← hf, h, hg]

end Model

namespace Model

private abbrev RawAt (n m : ℕ) := ∀ S : SSet.{w}, (raw S).X n →ₗ[F₂] Total S m

private def RawNatural {n m : ℕ} (F : RawAt.{w} n m) : Prop :=
  ∀ ⦃S T : SSet.{w}⦄ (f : S ⟶ T),
    (totalMap f m).comp (F S) = (F T).comp ((rawMap f).f n).hom

private theorem rawNatural_add {n m : ℕ} {F G : RawAt.{w} n m}
    (hF : RawNatural F) (hG : RawNatural G) : RawNatural (fun S => F S + G S) := by
  intro S T f
  rw [LinearMap.comp_add, LinearMap.add_comp, hF f, hG f]

private theorem rawNatural_left_boundary {n m : ℕ} {F : RawAt.{w} n (m+1)}
    (hF : RawNatural F) : RawNatural (fun S => (totalBoundary S m).comp (F S)) := by
  intro S T f
  rw [← LinearMap.comp_assoc, ← totalMap_boundary, LinearMap.comp_assoc, hF f,
    ← LinearMap.comp_assoc]

private theorem rawNatural_right_boundary {n m : ℕ} {F : RawAt.{w} n m}
    (hF : RawNatural F) : RawNatural (fun S => (F S).comp (rawBoundary S n)) := by
  intro S T f
  rw [← LinearMap.comp_assoc, hF f, LinearMap.comp_assoc, ← rawBoundary_natural,
    ← LinearMap.comp_assoc]

private abbrev RawFamily (k : ℕ) := ∀ n, RawAt.{w} n (k+n)

private def sourceTerm {k : ℕ} (z : ∀ n, Total (simplex.{w} n) (k+n+1)) :
    ∀ n, RawAt.{w} n (k+n) :=
  fun n => match n with
  | 0 => fun _ => 0
  | n+1 => fun S => (extendRaw (z n) S).comp (rawBoundary S n)

private theorem sourceTerm_natural {k : ℕ} (z : ∀ n, Total (simplex.{w} n) (k+n+1))
    (n : ℕ) : RawNatural (sourceTerm z n) := by
  cases n with
  | zero => intro S T f; simp [sourceTerm]
  | succ n =>
    exact rawNatural_right_boundary (F := fun S => extendRaw (z n) S) (fun {_ _} f => extendRaw_natural _ f)

private def fillElseZero (p m : ℕ) (x : Total (simplex.{w} p) m) :
    Total (simplex.{w} p) (m+1) :=
  open Classical in
  if h : ∃ y, totalBoundary (simplex p) m y = x then Classical.choose h else 0

private theorem fillElseZero_boundary (p m : ℕ) (x : Total (simplex.{w} p) m)
    (h : ∃ y, totalBoundary (simplex p) m y = x) :
    totalBoundary (simplex p) m (fillElseZero p m x) = x := by
  unfold fillElseZero
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private def primitiveValues {k : ℕ} (F : RawFamily.{w} k) :
    ∀ n, Total (simplex.{w} n) (k+n+1) :=
  fun n => match n with
  | 0 => fillElseZero 0 (k+0) (F 0 (simplex 0) (rawUniversal 0))
  | n+1 => fillElseZero (n+1) (k+(n+1))
    (F (n+1) (simplex (n+1)) (rawUniversal (n+1)) +
      extendRaw (primitiveValues F n) (simplex (n+1))
        (rawBoundary (simplex (n+1)) n (rawUniversal (n+1))))

private theorem primitiveValues_fill {k : ℕ} (F : RawFamily.{w} k)
    (hNat : ∀ n, RawNatural (F n))
    (hCycle : ∀ S n, (totalBoundary S (k+n)).comp (F (n+1) S) =
      (F n S).comp (rawBoundary S n))
    (hInitial : ∃ y, totalBoundary (simplex 0) (k+0) y = F 0 (simplex 0) (rawUniversal 0))
    (n : ℕ) (S : SSet.{w}) :
    (totalBoundary S (k+n)).comp (extendRaw (primitiveValues F n) S) =
      F n S + sourceTerm (primitiveValues F) n S := by
  induction n generalizing S with
  | zero =>
    apply raw_ext (fun {_ _} f => rawNatural_left_boundary (F := fun S => extendRaw _ S)
      (fun {_ _} g => extendRaw_natural _ g) f)
      (fun {_ _} f => rawNatural_add (hNat 0) (sourceTerm_natural (primitiveValues F) 0) f) _ S
    change totalBoundary (simplex 0) (k+0)
        (extendRaw (primitiveValues F 0) (simplex 0) (rawUniversal 0)) =
      F 0 (simplex 0) (rawUniversal 0) + 0
    rw [extendRaw_universal]
    simpa only [add_zero, primitiveValues] using fillElseZero_boundary 0 (k+0) _ hInitial
  | succ n ih =>
    apply raw_ext (fun {_ _} f => rawNatural_left_boundary (F := fun S => extendRaw _ S)
      (fun {_ _} g => extendRaw_natural _ g) f)
      (fun {_ _} f => rawNatural_add (hNat (n+1)) (sourceTerm_natural (primitiveValues F) (n+1)) f) _ S
    let T := simplex.{w} (n+1)
    let u := rawUniversal.{w} (n+1)
    let x := F (n+1) T u + extendRaw (primitiveValues F n) T (rawBoundary T n u)
    change totalBoundary T (k+(n+1)) (extendRaw (primitiveValues F (n+1)) T u) = x
    rw [extendRaw_universal]
    have hdx : totalBoundary T (k+n) x = 0 := by
      have eqn := LinearMap.congr_fun (hCycle T n) u
      have eqn' := LinearMap.congr_fun (ih T) (rawBoundary T n u)
      have hh : sourceTerm (primitiveValues F) n T (rawBoundary T n u) = 0 := by
        cases n with
        | zero => rfl
        | succ j =>
          change extendRaw (primitiveValues F j) T
            (rawBoundary T j (rawBoundary T (j+1) u)) = 0
          have zeroSq := LinearMap.congr_fun
            (congrArg ModuleCat.Hom.hom ((raw T).d_comp_d (j+2) (j+1) j)) u
          change rawBoundary T j (rawBoundary T (j+1) u) = 0 at zeroSq
          rw [zeroSq, map_zero]
      change totalBoundary T (k+n) (F (n+1) T u) = F n T (rawBoundary T n u) at eqn
      change totalBoundary T (k+n) (extendRaw (primitiveValues F n) T (rawBoundary T n u)) =
        F n T (rawBoundary T n u) + sourceTerm (primitiveValues F) n T (rawBoundary T n u) at eqn'
      dsimp only [x]
      rw [map_add, eqn, eqn', hh, add_zero, ZModModule.add_self]
    exact fillElseZero_boundary (n+1) (k+(n+1)) x (tensor_fill (n+1) (k+n) x hdx)


/-- Acyclic models for a natural cycle of maps from normalized chains.
The input is placed in bidegree (resolution degree, simplex degree). The
only separate filling condition is on the universal degree-zero simplex. -/
theorem normalized_primitive {k : ℕ}
    (F : ∀ n (S : SSet.{w}), C S n →ₗ[F₂] Total S (k+n))
    (hNat : ∀ n ⦃S T : SSet.{w}⦄ (f : S ⟶ T),
      (totalMap f (k+n)).comp (F n S) = (F n T).comp ((normalizedMap f).f n).hom)
    (hCycle : ∀ S n, (totalBoundary S (k+n)).comp (F (n+1) S) =
      (F n S).comp ((normalized S).d (n+1) n).hom)
    (hInitial : ∃ y, totalBoundary (simplex 0) (k+0) y =
      F 0 (simplex 0) (chainClass (simplex 0) (universal 0))) :
    ∃ H : ∀ n (S : SSet.{w}), C S n →ₗ[F₂] Total S (k+n+1),
      (∀ n ⦃S T : SSet.{w}⦄ (f : S ⟶ T),
        (totalMap f (k+n+1)).comp (H n S) = (H n T).comp ((normalizedMap f).f n).hom) ∧
      (∀ S, (totalBoundary S (k+0)).comp (H 0 S) = F 0 S) ∧
      (∀ S n, (totalBoundary S (k+(n+1))).comp (H (n+1) S) +
        (H n S).comp ((normalized S).d (n+1) n).hom = F (n+1) S) := by
  let G : RawFamily k := fun n S => (F n S).comp ((projection S).f n).hom
  have hG : ∀ n, RawNatural (G n) := by
    intro n S T f
    have hd :
        ((normalizedMap f).f n).hom.comp ((projection S).f n).hom =
          ((projection T).f n).hom.comp ((rawMap f).f n).hom :=
      congrArg ModuleCat.Hom.hom (congrArg (fun g => g.f n)
        (PInftyToNormalizedMooreComplex_naturality (freeMap f)).symm)
    dsimp only [G]
    rw [← LinearMap.comp_assoc, hNat n f, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc]
  have hGd : ∀ S n, (totalBoundary S (k+n)).comp (G (n+1) S) =
      (G n S).comp (rawBoundary S n) := by
    intro S n
    have hd :
        ((normalized S).d (n+1) n).hom.comp ((projection S).f (n+1)).hom =
          ((projection S).f n).hom.comp (rawBoundary S n) :=
      congrArg ModuleCat.Hom.hom ((projection S).comm (n+1) n)
    dsimp only [G]
    rw [← LinearMap.comp_assoc, hCycle, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc]
  let z := primitiveValues G
  let H := fun n (S : SSet.{w}) => (extendRaw (z n) S).comp ((inclusion S).f n).hom
  have hI (S : SSet.{w}) (n : ℕ) :
      ((projection S).f n).hom.comp ((inclusion S).f n).hom = LinearMap.id :=
    congrArg ModuleCat.Hom.hom
      (congrArg (fun g => g.f n) (splitMonoInclusionOfMooreComplexMap (freeChains S)).id)
  have hz (S : SSet.{w}) (n : ℕ) : (totalBoundary S (k+n)).comp (H n S) =
      F n S + (sourceTerm z n S).comp ((inclusion S).f n).hom := by
    have e := primitiveValues_fill G hG hGd hInitial n S
    dsimp only [H, z]
    rw [← LinearMap.comp_assoc, e, LinearMap.add_comp]
    change (G n S).comp ((inclusion S).f n).hom + _ = _
    dsimp only [G]
    rw [LinearMap.comp_assoc, hI, LinearMap.comp_id]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro n S T f
    have hIncl :
        ((rawMap f).f n).hom.comp ((inclusion S).f n).hom =
          ((inclusion T).f n).hom.comp ((normalizedMap f).f n).hom :=
      congrArg ModuleCat.Hom.hom (congrArg (fun g => g.f n)
        ((inclusionOfMooreComplex _).naturality (freeMap f)).symm)
    dsimp only [H]
    rw [← LinearMap.comp_assoc, extendRaw_natural, LinearMap.comp_assoc, hIncl,
      ← LinearMap.comp_assoc]
  · intro S
    simpa only [sourceTerm, LinearMap.zero_comp, add_zero] using hz S 0
  · intro S n
    have hd :
        (rawBoundary S n).comp ((inclusion S).f (n+1)).hom =
          ((inclusion S).f n).hom.comp ((normalized S).d (n+1) n).hom :=
      congrArg ModuleCat.Hom.hom ((inclusion S).comm (n+1) n)
    rw [hz]
    change F (n+1) S + ((extendRaw (z n) S).comp (rawBoundary S n)).comp
        ((inclusion S).f (n+1)).hom + H n S ∘ₗ ((normalized S).d (n+1) n).hom = _
    rw [LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc]
    change F (n+1) S + (H n S ∘ₗ ((normalized S).d (n+1) n).hom) +
      (H n S ∘ₗ ((normalized S).d (n+1) n).hom) = _
    rw [add_assoc, ZModModule.add_self, add_zero]

end Model

/-! The graded algebra of operations uses transfers only in the target degree. -/

private def regrade (S : SSet.{w}) {a b : ℕ} (h : a = b) :
    Total S a →ₗ[F₂] Total S b := by subst b; exact LinearMap.id

@[simp] private theorem regrade_refl (S : SSet.{w}) (n : ℕ) :
    regrade S (rfl : n = n) = LinearMap.id := rfl

private theorem regrade_trans (S : SSet.{w}) {a b c : ℕ} (h : a = b) (k : b = c) :
    (regrade S k).comp (regrade S h) = regrade S (h.trans k) := by
  subst b; subst c; simp

private theorem cast_operation (S : SSet.{w}) {n a b : ℕ} (h : a = b)
    (f : C S n →ₗ[F₂] Total S a) :
    cast (congrArg (fun k => C S n →ₗ[F₂] Total S k) h) f = (regrade S h).comp f := by
  subst b; simp

private theorem boundary_regrade (S : SSet.{w}) {a b : ℕ} (h : a = b) :
    (totalBoundary S b).comp (regrade S (congrArg Nat.succ h)) =
      (regrade S h).comp (totalBoundary S a) := by
  subst b; simp

private theorem norm_regrade (S : SSet.{w}) {a b : ℕ} (h : a = b) :
    (Specs.norm S b).comp (regrade S h) = (regrade S h).comp (Specs.norm S a) := by
  subst b; simp

private theorem map_regrade {S T : SSet.{w}} (f : S ⟶ T) {a b : ℕ} (h : a = b) :
    (totalMap f b).comp (regrade S h) = (regrade T h).comp (totalMap f a) := by
  subst b; simp

private theorem diff_zero {k : ℕ} (F : Operation.{w} (k+1)) (S : SSet.{w}) :
    differential F S 0 = (totalBoundary S (0+k)).comp (F S 0) := rfl

private theorem diff_succ {k : ℕ} (F : Operation.{w} (k+1)) (S : SSet.{w}) (n : ℕ) :
    differential F S (n+1) = (totalBoundary S (n+1+k)).comp (F S (n+1)) +
      ((regrade S (show n+(k+1) = n+1+k by omega)).comp (F S n)).comp
        ((normalized S).d (n+1) n).hom := by
  dsimp only [differential, Nat.add_one]
  rw [cast_operation S (show n+(k+1) = n+1+k by omega)]

private theorem diff_add {k : ℕ} (F G : Operation.{w} (k+1)) (S : SSet.{w}) (n : ℕ) :
    differential (fun T m => F T m + G T m) S n =
      differential F S n + differential G S n := by
  cases n with
  | zero => simp only [diff_zero, LinearMap.comp_add]
  | succ n =>
    simp only [diff_succ, LinearMap.comp_add, LinearMap.add_comp]
    abel

private theorem diff_zero_op (k : ℕ) (S : SSet.{w}) (n : ℕ) :
    differential (fun _ _ => 0 : Operation.{w} (k+1)) S n = 0 := by
  cases n <;> simp [diff_zero, diff_succ]

private theorem norm_boundary (S : SSet.{w}) (n : ℕ) :
    (totalBoundary S n).comp (Specs.norm S (n+1)) =
      (Specs.norm S n).comp (totalBoundary S n) := by
  simp only [Specs.norm, LinearMap.comp_add, LinearMap.add_comp,
    LinearMap.comp_id, LinearMap.id_comp, swap_boundary]

private theorem diff_norm {k : ℕ} (F : Operation.{w} (k+1)) (S : SSet.{w}) (n : ℕ) :
    differential (normOperation F) S n = normOperation (differential F) S n := by
  cases n with
  | zero =>
    simp only [diff_zero, normOperation, Nat.add_succ, ← LinearMap.comp_assoc, norm_boundary]
  | succ n =>
    simp only [diff_succ, normOperation, Nat.add_succ, LinearMap.comp_add,
      ← LinearMap.comp_assoc, norm_boundary, norm_regrade]

private theorem norm_norm {k : ℕ} (F : Operation.{w} k) (S : SSet.{w}) (n : ℕ) :
    normOperation (normOperation F) S n = 0 := by
  simp only [normOperation, ← LinearMap.comp_assoc, norm_squared, LinearMap.zero_comp]

private theorem norm_add {k : ℕ} (F G : Operation.{w} k) (S : SSet.{w}) (n : ℕ) :
    normOperation (fun T m => F T m + G T m) S n =
      normOperation F S n + normOperation G S n :=
  LinearMap.comp_add _ _ _

private theorem norm_natural {k : ℕ} (F : Operation.{w} k) (h : Natural F) :
    Natural (normOperation F) := by
  intro S T f n x
  have hn : (totalMap f (n+k)).comp (Specs.norm S (n+k)) =
      (Specs.norm T (n+k)).comp (totalMap f (n+k)) := by
    simp only [Specs.norm, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_id,
      LinearMap.id_comp, swap_natural]
  change totalMap f (n+k) (Specs.norm S (n+k) (F S n x)) =
    Specs.norm T (n+k) (F T n ((normalizedMap f).f n x))
  exact (LinearMap.congr_fun hn (F S n x)).trans
    (congrArg (Specs.norm T (n+k)) (h f n x))

private theorem natural_add {k : ℕ} {F G : Operation.{w} k}
    (hF : Natural F) (hG : Natural G) : Natural (fun S n => F S n + G S n) := by
  intro S T f n x
  simp only [LinearMap.add_apply, map_add, hF f n x, hG f n x]

private abbrev IsCycle {k : ℕ} (F : Operation.{w} k) : Prop :=
  ∀ S n, ((totalBoundary S (n+k)).comp
    (regrade S (show n+1+k = n+k+1 by omega))).comp (F S (n+1)) =
    (F S n).comp ((normalized S).d (n+1) n).hom

private theorem operation_primitive {k : ℕ} (F : Operation.{w} k)
    (hNat : Natural F) (hCycle : IsCycle F)
    (hInitial : ∃ y, totalBoundary (Model.simplex 0) (0+k) y =
      F (Model.simplex 0) 0 (chainClass (Model.simplex 0) (Model.universal 0))) :
    ∃ H : Operation.{w} (k+1), Natural H ∧ ∀ S n, differential H S n = F S n := by
  let G : ∀ n (S : SSet.{w}), C S n →ₗ[F₂] Total S (k+n) :=
    fun n S => (regrade S (Nat.add_comm n k)).comp (F S n)
  have hGnat (n) {S T : SSet.{w}} (f : S ⟶ T) :
      (totalMap f (k+n)).comp (G n S) = (G n T).comp ((normalizedMap f).f n).hom := by
    dsimp only [G]
    rw [← LinearMap.comp_assoc, map_regrade, LinearMap.comp_assoc]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, hNat f n x]
  have hGcycle (S : SSet.{w}) (n) :
      (totalBoundary S (k+n)).comp (G (n+1) S) = (G n S).comp ((normalized S).d (n+1) n).hom := by
    dsimp only [G]
    let h : n+1+k = n+k+1 := by omega
    let e : n+k = k+n := Nat.add_comm n k
    have hcast : regrade S (Nat.add_comm (n+1) k) =
        (regrade S (congrArg Nat.succ e)).comp (regrade S h) :=
      (regrade_trans S h (congrArg Nat.succ e)).symm
    simp only [hcast, ← LinearMap.comp_assoc, boundary_regrade S e]
    simpa only [← LinearMap.comp_assoc] using
      congrArg (fun L => (regrade S e).comp L) (hCycle S n)
  have hGinit : ∃ y, totalBoundary (Model.simplex 0) (k+0) y =
      G 0 (Model.simplex 0) (chainClass (Model.simplex 0) (Model.universal 0)) := by
    obtain ⟨y, hy⟩ := hInitial
    let S := Model.simplex.{w} 0
    let h : 0+k = k+0 := Nat.add_comm 0 k
    exact ⟨regrade S (congrArg Nat.succ h) y,
      (LinearMap.congr_fun (boundary_regrade S h) y).trans
        (congrArg (regrade S h) hy)⟩
  obtain ⟨P, hPnat, hPzero, hPsucc⟩ := Model.normalized_primitive G hGnat hGcycle hGinit
  let H : Operation.{w} (k+1) :=
    fun S n => (regrade S (show k+n+1 = n+(k+1) by omega)).comp (P n S)
  refine ⟨H, ?_, ?_⟩
  · intro S T f n x
    have e := hPnat n f
    exact (LinearMap.congr_fun (map_regrade f (show k+n+1 = n+(k+1) by omega))
        (P n S x)).trans (congrArg (regrade T (show k+n+1 = n+(k+1) by omega))
        (LinearMap.congr_fun e x))
  · intro S n
    cases n with
    | zero =>
      rw [diff_zero]
      change (totalBoundary S (0+k)).comp
        ((regrade S (congrArg Nat.succ (Nat.add_comm k 0))).comp (P 0 S)) = F S 0
      rw [← LinearMap.comp_assoc, boundary_regrade S (Nat.add_comm k 0), LinearMap.comp_assoc]
      have hh := congrArg (fun L => (regrade S (Nat.add_comm k 0)).comp L) (hPzero S)
      simpa only [G, ← LinearMap.comp_assoc, regrade_trans, regrade_refl, LinearMap.id_comp]
        using hh
    | succ n =>
      rw [diff_succ]
      let e : k+(n+1) = n+1+k := Nat.add_comm k (n+1)
      change (totalBoundary S (n+1+k)).comp
        ((regrade S (congrArg Nat.succ e)).comp (P (n+1) S)) +
        ((regrade S (show n+(k+1) = n+1+k by omega)).comp
         ((regrade S (show k+n+1 = n+(k+1) by omega)).comp (P n S))).comp
          ((normalized S).d (n+1) n).hom = F S (n+1)
      simp only [← LinearMap.comp_assoc, boundary_regrade S e, regrade_trans]
      have hh := congrArg (fun L => (regrade S e).comp L) (hPsucc S n)
      simpa only [G, LinearMap.comp_add, ← LinearMap.comp_assoc, regrade_trans,
        regrade_refl, LinearMap.id_comp] using hh

private theorem diffs_zero_isCycle {k : ℕ} {F : Operation.{w} (k+1)}
    (h : ∀ S n, differential F S n = 0) : IsCycle F := by
  intro S n
  let a : n+1+k = n+k+1 := by omega
  have he := h S (n+1)
  rw [diff_succ] at he
  have e := congrArg (fun L => (regrade S a).comp L) he
  simp only [LinearMap.comp_add, LinearMap.comp_zero, ← LinearMap.comp_assoc,
    ← boundary_regrade, regrade_trans, regrade_refl, LinearMap.id_comp] at e
  exact eq_neg_of_add_eq_zero_left e |>.trans (ZModModule.neg_eq_self _)

private theorem positive_primitive {k : ℕ} (F : Operation.{w} (k+1))
    (hNat : Natural F) (hCycle : ∀ S n, differential F S n = 0) :
    ∃ H : Operation.{w} (k+1+1), Natural H ∧ ∀ S n, differential H S n = F S n := by
  apply operation_primitive F hNat (diffs_zero_isCycle hCycle)
  apply Model.tensor_fill
  exact LinearMap.congr_fun (hCycle (Model.simplex 0) 0)
    (chainClass (Model.simplex 0) (Model.universal 0))


private def chosenPrimitive {k : ℕ} (F : Operation.{w} k) : Operation.{w} (k+1) :=
  open Classical in
  if h : ∃ H : Operation.{w} (k+1), Natural H ∧ ∀ S n, differential H S n = F S n then
    Classical.choose h
  else fun _ _ => 0

private theorem chosenPrimitive_spec {k : ℕ} (F : Operation.{w} k)
    (h : ∃ H : Operation.{w} (k+1), Natural H ∧ ∀ S n, differential H S n = F S n) :
    Natural (chosenPrimitive F) ∧ ∀ S n, differential (chosenPrimitive F) S n = F S n := by
  unfold chosenPrimitive
  rw [dite_eq_left h]
  exact Classical.choose_spec h

private def homotopyValues (D E : ∀ i, Operation.{w} i) :
    ∀ i, Operation.{w} (i+1) :=
  fun i => match i with
  | 0 => fun _ _ => 0
  | i+1 => chosenPrimitive
      (fun S n => D (i+1) S n + E (i+1) S n + normOperation (homotopyValues D E i) S n)

private theorem homotopyValues_spec (D E : ∀ i, Operation.{w} i)
    (hD : Coherent D) (hE : Coherent E) (h0 : ∀ S n, D 0 S n = E 0 S n) (i : ℕ) :
    Natural (homotopyValues D E i) ∧
      (∀ S n, normOperation (differential (homotopyValues D E i)) S n =
        normOperation (fun T m => D i T m + E i T m) S n) ∧
      (match i with
      | 0 => ∀ S n, differential (homotopyValues D E 0) S n = D 0 S n + E 0 S n
      | i+1 => ∀ S n, differential (homotopyValues D E (i+1)) S n +
          normOperation (homotopyValues D E i) S n = D (i+1) S n + E (i+1) S n) := by
  induction i with
  | zero =>
    have h : ∀ S n, differential (homotopyValues D E 0) S n = D 0 S n + E 0 S n := by
      intro S n
      change differential (fun _ _ => 0 : Operation.{w} 1) S n = _
      rw [diff_zero_op, h0 S n, ZModModule.add_self]
    exact ⟨by intro S T f n x; simp [homotopyValues], fun S n =>
      congrArg ((Specs.norm S (n+0)).comp) (h S n), h⟩
  | succ i ih =>
    let F : Operation.{w} (i+1) :=
      fun S n => D (i+1) S n + E (i+1) S n + normOperation (homotopyValues D E i) S n
    have hf : Natural F :=
      natural_add (natural_add (hD.1 (i+1)) (hE.1 (i+1))) (norm_natural _ ih.1)
    have hc (S : SSet.{w}) (n : ℕ) : differential F S n = 0 := by
      simp only [F, diff_add, diff_norm, hD.2.2 i S n, hE.2.2 i S n, ih.2.1 S n, norm_add]
      exact ZModModule.add_self _
    obtain ⟨hn, he⟩ := chosenPrimitive_spec F (positive_primitive F hf hc)
    change Natural (chosenPrimitive F) ∧ _ ∧ _
    refine ⟨hn, ?_, ?_⟩
    · intro S n
      change (Specs.norm S (n+(i+1))).comp (differential (chosenPrimitive F) S n) = _
      rw [he]
      exact (norm_add (fun T m => D (i+1) T m + E (i+1) T m)
        (normOperation (homotopyValues D E i)) S n).trans
        (by rw [norm_norm, add_zero])
    · intro S n
      change differential (chosenPrimitive F) S n + _ = _
      rw [he]
      dsimp only [F]
      rw [add_assoc, ZModModule.add_self, add_zero]

theorem uniqueness : Specs.Expected.uniqueness.{w} := by
  intro D E hD hE h0
  refine ⟨homotopyValues D E, ?_, ?_, ?_⟩
  · intro i
    exact (homotopyValues_spec D E hD hE h0 i).1
  · exact (homotopyValues_spec D E hD hE h0 0).2.2
  · intro i
    exact (homotopyValues_spec D E hD hE h0 (i+1)).2.2

/-- The higher diagonal obtained by successively filling the norm of
the preceding operation, starting with the Alexander–Whitney diagonal. -/
def coherentDiagonal : ∀ i, Operation.{w} i :=
  fun i => match i with
  | 0 => higherDiagonal 0
  | i+1 => chosenPrimitive (normOperation (coherentDiagonal i))

private theorem diagonal_first_primitive :
    ∃ H : Operation.{w} 1, Natural H ∧ ∀ S n,
      differential H S n = normOperation (higherDiagonal 0) S n := by
  apply operation_primitive _ (norm_natural _ (higherDiagonal_natural 0))
  · intro S n
    change ((_ : Total S (n+1) →ₗ[F₂] Total S n).comp
      (regrade S rfl)).comp ((Specs.norm S (n+1)).comp (higherDiagonal 0 S (n+1))) =
        ((Specs.norm S n).comp (higherDiagonal 0 S n)).comp ((normalized S).d (n+1) n).hom
    simp only [regrade_refl, LinearMap.comp_id, ← LinearMap.comp_assoc, norm_boundary]
    simpa only [Nat.add_zero, ← LinearMap.comp_assoc] using
      congrArg ((Specs.norm S n).comp) (higherDiagonal_zero_chain S n)
  · refine ⟨0, ?_⟩
    rw [map_zero, norm_top]
    rfl

private theorem coherentDiagonal_succ (i : ℕ) :
    Natural (coherentDiagonal.{w} (i+1)) ∧
      ∀ (S : SSet.{w}) n, differential (coherentDiagonal (i+1)) S n =
        normOperation (coherentDiagonal i) S n := by
  induction i with
  | zero =>
    change Natural (chosenPrimitive (normOperation (higherDiagonal.{w} 0))) ∧ _
    exact chosenPrimitive_spec _ diagonal_first_primitive
  | succ i ih =>
    change Natural (chosenPrimitive (normOperation (coherentDiagonal.{w} (i+1)))) ∧
      ∀ S n, differential (chosenPrimitive (normOperation (coherentDiagonal (i+1)))) S n = _
    apply chosenPrimitive_spec
    apply positive_primitive _ (norm_natural _ ih.1)
    intro S n
    rw [diff_norm]
    change (Specs.norm S (n+i)).comp (differential (coherentDiagonal (i+1)) S n) = 0
    rw [ih.2]
    exact norm_norm (coherentDiagonal i) S n

theorem coherentDiagonal_coherent : Coherent (coherentDiagonal.{w}) := by
  refine ⟨?_, higherDiagonal_zero_chain, fun i => (coherentDiagonal_succ i).2⟩
  intro i
  cases i with
  | zero => exact higherDiagonal_natural 0
  | succ i => exact (coherentDiagonal_succ i).1


namespace Model

private abbrev vertexMap {p n : ℕ} (s : simplex.{w} p _⦋n⦌) : ⦋n⦌ ⟶ ⦋p⦌ :=
  SSet.stdSimplex.objEquiv s

private theorem vertex_class_zero {p n : ℕ} (s : simplex.{w} p _⦋n⦌)
    (h : ¬ Function.Injective (vertexMap s).toOrderHom) : chainClass (simplex p) s = 0 := by
  have e : (simplex p).map (vertexMap s).op (universal p) = s := by
    change SSet.stdSimplex.objEquiv.symm (vertexMap s ≫ 𝟙 ⦋p⦌) = _
    simp
  exact e ▸ class_of_noninjective (simplex p) (vertexMap s) h (universal p)

private theorem above_model_zero {p n : ℕ} (hn : p < n) (x : C (simplex.{w} p) n) :
    x = 0 := by
  have e : (LinearMap.id : C (simplex.{w} p) n →ₗ[F₂] C (simplex p) n) = 0 := by
    apply class_ext
    intro s
    exact vertex_class_zero s (fun h => by
      have hc := Fintype.card_le_of_injective _ h
      simp only [SimplexCategory.len_mk, Fintype.card_fin] at hc
      omega)
  exact LinearMap.congr_fun e x

private theorem total_above_model_zero {p m : ℕ} (h : p+p < m) (x : Total (simplex.{w} p) m) :
    x = 0 := by
  funext j
  have hj := j.property
  have he : p < j.val.1 ∨ p < j.val.2 := by omega
  rcases he with hl | hr
  · let : Subsingleton (C (simplex.{w} p) j.val.1) :=
      ⟨fun a b => (above_model_zero hl a).trans (above_model_zero hl b).symm⟩
    exact Subsingleton.elim _ _
  · let : Subsingleton (C (simplex.{w} p) j.val.2) :=
      ⟨fun a b => (above_model_zero hr a).trans (above_model_zero hr b).symm⟩
    exact Subsingleton.elim _ _

private theorem total_top_model_off {n : ℕ} (x : Total (simplex.{w} n) (n+n))
    (j : Split (n+n)) (hj : j.val ≠ (n,n)) : x j = 0 := by
  have h : n < j.val.1 ∨ n < j.val.2 := by
    by_contra! h
    apply hj
    have he := j.property
    exact Prod.ext (by omega) (by omega)
  rcases h with h | h
  · let : Subsingleton (C (simplex.{w} n) j.val.1) :=
      ⟨fun a b => (above_model_zero h a).trans (above_model_zero h b).symm⟩
    exact Subsingleton.elim _ _
  · let : Subsingleton (C (simplex.{w} n) j.val.2) :=
      ⟨fun a b => (above_model_zero h a).trans (above_model_zero h b).symm⟩
    exact Subsingleton.elim _ _

private theorem top_vertex_unique {n : ℕ} (s : simplex.{w} n _⦋n⦌)
    (hs : Function.Injective (vertexMap s).toOrderHom) : s = universal n := by
  have hm : StrictMono (vertexMap s).toOrderHom :=
    (vertexMap s).toOrderHom.monotone.strictMono_of_injective hs
  have hSurj := Finite.surjective_of_injective hs
  have he : ⇑(vertexMap s).toOrderHom = (id : Fin (n+1) → Fin (n+1)) :=
    (hm.range_inj_of_wellFoundedLT strictMono_id).mp
      ((Set.range_eq_univ.mpr hSurj).trans Set.range_id.symm)
  apply SSet.stdSimplex.objEquiv.injective
  change vertexMap s = 𝟙 _
  apply SimplexCategory.Hom.ext
  exact DFunLike.ext' he

private abbrev topClass (n : ℕ) : C (simplex.{w} n) n :=
  chainClass (simplex n) (universal n)

private abbrev geometricFace (n : ℕ) (j : Fin (n+2)) : simplex.{w} (n+1) _⦋n⦌ :=
  (simplex (n+1)).δ j (universal (n+1))

private theorem geometricFace_vertex (n : ℕ) (j : Fin (n+2)) :
    vertexMap (geometricFace.{w} n j) = SimplexCategory.δ j := by
  change SimplexCategory.δ j ≫ 𝟙 _ = _
  simp

private theorem geometricFace_injective (n : ℕ) (j : Fin (n+2)) :
    Function.Injective (vertexMap (geometricFace.{w} n j)).toOrderHom := by
  rw [geometricFace_vertex]
  exact Fin.succAbove_right_injective

private theorem geometricFace_distinct (n : ℕ) :
    Function.Injective (geometricFace.{w} n) := by
  intro j k h
  apply SimplexCategory.δ_injective
  simpa only [geometricFace_vertex] using congrArg vertexMap h

/-- Evaluation at a nondegenerate model simplex on normalized chains. -/
private def coefficient {p n : ℕ} (s : simplex.{w} p _⦋n⦌) :
    C (simplex p) n →ₗ[F₂] F₂ :=
  (Finsupp.lapply s).comp ((inclusion (simplex p)).f n).hom

private theorem coefficient_class {p n : ℕ} (s t : simplex.{w} p _⦋n⦌)
    (hs : Function.Injective (vertexMap s).toOrderHom) :
    coefficient s (chainClass (simplex p) t) = if t = s then 1 else 0 := by
  let S := simplex.{w} p
  let f : (freeChains S) _⦋n⦌ ⟶ ModuleCat.of F₂ (ULift.{w} F₂) :=
    ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp (Finsupp.lapply s))
  have hf : DegeneraciesVanish (X := freeChains S) f := by
    cases n with
    | zero => trivial
    | succ n =>
      rw [degeneraciesVanish_succ_iff]
      intro j
      apply ModuleCat.hom_ext
      apply Finsupp.lhom_ext
      intro u r
      apply ULift.ext
      change (Finsupp.mapDomain (S.σ j) (Finsupp.single u r)) s = 0
      rw [Finsupp.mapDomain_single, Finsupp.single_apply, ite_eq_right]
      intro h
      have he : vertexMap (S.σ j u) = SimplexCategory.σ j ≫ vertexMap u := rfl
      rw [← h, he] at hs
      have hinj : Function.Injective (SimplexCategory.σ j).toOrderHom :=
        fun a b e => hs (congrArg (vertexMap u).toOrderHom e)
      have finite : n+2 ≤ n+1 := by
        simpa using Fintype.card_le_of_injective _ hinj
      omega
  have hQ := (degeneraciesVanish_iff_QInfty_f_comp f).1 hf
  have hP : (PInfty (X := freeChains S)).f n ≫ f = f := by
    have e := congrArg (fun g => g ≫ f) (PInfty_f_add_QInfty_f (X := freeChains S) n)
    simpa only [Preadditive.add_comp, hQ, add_zero, Category.id_comp] using e
  have hPi := congrArg (fun g => g.f n)
    (PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap (freeChains S))
  change (projection S).f n ≫ (inclusion S).f n = _ at hPi
  rw [← hPi, Category.assoc] at hP
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hP) (Finsupp.single t (1 : F₂))
  exact (congrArg ULift.down h).trans Finsupp.single_apply

private def faceCoefficient (n : ℕ) : C (simplex.{w} (n+1)) n →ₗ[F₂] F₂ :=
  coefficient (geometricFace n 0)

private theorem faceCoefficient_face (n : ℕ) (j : Fin (n+2)) :
    faceCoefficient.{w} n (chainClass (simplex (n+1)) (geometricFace n j)) =
      if j = 0 then 1 else 0 := by
  rw [faceCoefficient, coefficient_class _ _ (geometricFace_injective n 0)]
  simp only [(geometricFace_distinct n).eq_iff]

private theorem faceCoefficient_boundary (n : ℕ) :
    faceCoefficient.{w} n (((normalized (simplex (n+1))).d (n+1) n).hom (topClass (n+1))) = 1 := by
  rw [class_boundary, map_sum]
  simp only [faceCoefficient_face, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem top_class_ext {n : ℕ} {M : Type*} [AddCommGroup M] [Module F₂ M]
    {f g : C (simplex.{w} n) n →ₗ[F₂] M} (h : f (topClass n) = g (topClass n)) : f = g := by
  apply class_ext
  intro s
  by_cases hs : Function.Injective (vertexMap s).toOrderHom
  · rw [top_vertex_unique s hs]
    exact h
  · rw [vertex_class_zero s hs, map_zero, map_zero]

end Model

private theorem regrade_apply (S : SSet.{w}) {a b : ℕ} (h : a = b)
    (x : Total S a) (j : Split b) :
    regrade S h x j = x ⟨j.val, j.property.trans h.symm⟩ := by
  subst b
  rfl

private def evaluateTensor {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module F₂ M] [Module F₂ N] (f : M →ₗ[F₂] F₂) (g : N →ₗ[F₂] F₂) :
    (M ⊗[F₂] N) →ₗ[F₂] F₂ :=
  (TensorProduct.lid F₂ F₂).toLinearMap.comp (TensorProduct.map f g)

@[simp] private theorem evaluateTensor_tmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module F₂ M] [Module F₂ N] (f : M →ₗ[F₂] F₂) (g : N →ₗ[F₂] F₂)
    (x : M) (y : N) : evaluateTensor f g (x ⊗ₜ[F₂] y) = f x * g y := rfl

private theorem evaluateTensor_swap {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module F₂ M] [Module F₂ N] (f : M →ₗ[F₂] F₂) (g : N →ₗ[F₂] F₂)
    (x : N ⊗[F₂] M) :
    evaluateTensor f g (TensorProduct.comm F₂ N M x) = evaluateTensor g f x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [mul_comm]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem evaluateTensor_left {M N P : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module F₂ M] [Module F₂ N] [Module F₂ P]
    (f : M →ₗ[F₂] F₂) (g : N →ₗ[F₂] F₂) (v : P →ₗ[F₂] M)
    (x : P ⊗[F₂] N) :
    evaluateTensor f g (v.rTensor N x) = evaluateTensor (f.comp v) g x := by
  unfold evaluateTensor
  simp only [LinearMap.comp_apply, LinearMap.rTensor, TensorProduct.map_map, LinearMap.comp_id]

private theorem evaluateTensor_right {M N P : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module F₂ M] [Module F₂ N] [Module F₂ P]
    (f : M →ₗ[F₂] F₂) (g : N →ₗ[F₂] F₂) (v : P →ₗ[F₂] N)
    (x : M ⊗[F₂] P) :
    evaluateTensor f g (v.lTensor M x) = evaluateTensor f (g.comp v) x := by
  unfold evaluateTensor
  simp only [LinearMap.comp_apply, LinearMap.lTensor, TensorProduct.map_map, LinearMap.comp_id]

private theorem operation_above (i : ℕ) (F : Operation.{w} i) (hF : Natural F)
    (S : SSet.{w}) (n : ℕ) (h : n < i) :
    F S n = 0 := by
  apply class_ext
  intro s
  let f : Model.simplex n ⟶ S := SSet.yonedaEquiv.symm s
  have hu : (normalizedMap f).f n (Model.topClass n) = chainClass S s := by
    rw [normalizedMap_class]
    exact congrArg (chainClass S) (SSet.yonedaEquiv.apply_symm_apply s)
  change F S n (chainClass S s) = 0
  rw [← hu, ← hF f, Model.total_above_model_zero (show n+n < n+i by omega)
    (F (Model.simplex n) n (Model.topClass n)), map_zero]

private theorem component_eval_self (D : ∀ i, Operation.{w} i) (hd : Coherent D)
    (S : SSet.{w}) (n : ℕ) (x : C S (n+1)) (l : C S n →ₗ[F₂] F₂) :
    evaluateTensor (l.comp ((normalized S).d (n+1) n).hom) l
        (D n S (n+1) x ⟨(n+1,n), by omega⟩) +
      evaluateTensor l (l.comp ((normalized S).d (n+1) n).hom)
        (D n S (n+1) x ⟨(n,n+1), by omega⟩) =
      evaluateTensor l l (D n S n (((normalized S).d (n+1) n).hom x) ⟨(n,n),rfl⟩) := by
  cases n with
  | zero =>
    have h := congrFun (LinearMap.congr_fun (hd.2.1 S 0) x) ⟨(0,0),rfl⟩
    have hv := congrArg (evaluateTensor l l) h
    simpa only [LinearMap.comp_apply, totalBoundary, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      evaluateTensor_left, evaluateTensor_right] using hv
  | succ n =>
    let j : Split (n+1+1+n) := ⟨(n+1,n+1), by omega⟩
    have h := LinearMap.congr_fun (hd.2.2 n S (n+1+1)) x
    rw [diff_succ] at h
    have hv := congrArg (evaluateTensor l l) (congrFun h j)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply, map_add, regrade_apply,
      normOperation, Specs.norm, LinearMap.id_apply, swap_tensor] at hv
    have hv' : evaluateTensor l l
          (totalBoundary S (n+1+1+n) (D (n+1) S (n+1+1) x) j) +
        evaluateTensor l l
          (D (n+1) S (n+1) (((normalized S).d (n+1+1) (n+1)).hom x)
            ⟨(n+1,n+1),rfl⟩) = 0 := by
      rw [evaluateTensor_swap, ZModModule.add_self] at hv
      exact hv
    have hh := (eq_neg_of_add_eq_zero_left hv').trans (ZModModule.neg_eq_self _)
    simpa only [j, totalBoundary, LinearMap.coe_mk, AddHom.coe_mk, map_add, evaluateTensor_left,
      evaluateTensor_right] using hh

private theorem top_tensor_eval (D : ∀ i, Operation.{w} i) (hd : Coherent D)
    (n : ℕ) :
    let S := Model.simplex.{w} (n+1)
    let x := Model.topClass (n+1)
    let l := Model.faceCoefficient n
    let g := l.comp ((normalized S).d (n+1) n).hom
    evaluateTensor g g (D (n+1) S (n+1) x ⟨(n+1,n+1),rfl⟩) =
      evaluateTensor l l (D n S n (((normalized S).d (n+1) n).hom x) ⟨(n,n),rfl⟩) := by
  dsimp only
  let S := Model.simplex.{w} (n+1)
  let x := Model.topClass.{w} (n+1)
  let l := Model.faceCoefficient.{w} n
  let d := ((normalized S).d (n+1) n).hom
  let g := l.comp d
  let j : Split (n+1+n) := ⟨(n+1,n),rfl⟩
  have h := LinearMap.congr_fun (hd.2.2 n S (n+1)) x
  rw [diff_succ, operation_above (n+1) (D (n+1)) (hd.1 _) S n (by omega)] at h
  simp only [LinearMap.comp_zero, LinearMap.zero_comp, add_zero, LinearMap.comp_apply] at h
  have hv := congrArg (evaluateTensor g l) (congrFun h j)
  change evaluateTensor g l
    ((((normalized S).d (n+1+1) (n+1)).hom.rTensor (C S n))
        (D (n+1) S (n+1) x ⟨(n+1+1,n), by omega⟩) +
      (d.lTensor (C S (n+1))) (D (n+1) S (n+1) x ⟨(n+1,n+1),rfl⟩)) =
    evaluateTensor g l
      (D n S (n+1) x j + TensorProduct.comm F₂ (C S n) (C S (n+1))
        (D n S (n+1) x ⟨(n,n+1), by omega⟩)) at hv
  have hz := Model.total_top_model_off (D (n+1) S (n+1) x)
    ⟨(n+1+1,n), by omega⟩ (by intro h; have z := congrArg Prod.fst h; dsimp at z; omega)
  rw [hz, map_zero, zero_add, evaluateTensor_right, map_add, evaluateTensor_swap] at hv
  change evaluateTensor g g _ = _ at hv
  change evaluateTensor g g _ = evaluateTensor l l (D n S n (d x) ⟨(n,n),rfl⟩)
  rw [hv, component_eval_self D hd]


private theorem top_value_transport (n : ℕ) (F : Operation.{w} n) (hF : Natural F)
    (ht : F (Model.simplex n) n (Model.topClass n) ⟨(n,n),rfl⟩ =
      Model.topClass n ⊗ₜ[F₂] Model.topClass n)
    (S : SSet.{w}) (s : S _⦋n⦌) :
    F S n (chainClass S s) ⟨(n,n),rfl⟩ = chainClass S s ⊗ₜ[F₂] chainClass S s := by
  let f : Model.simplex n ⟶ S := SSet.yonedaEquiv.symm s
  have hu : (normalizedMap f).f n (Model.topClass n) = chainClass S s := by
    rw [normalizedMap_class]
    exact congrArg (chainClass S) (SSet.yonedaEquiv.apply_symm_apply s)
  rw [← hu, ← hF f]
  change TensorProduct.map ((normalizedMap f).f n).hom ((normalizedMap f).f n).hom
    (F (Model.simplex n) n (Model.topClass n) ⟨(n,n),rfl⟩) = _
  rw [ht, TensorProduct.map_tmul]

private theorem top_eval_injective (n : ℕ) :
    let g := (Model.faceCoefficient.{w} n).comp
      ((normalized (Model.simplex (n+1))).d (n+1) n).hom
    Function.Injective (evaluateTensor g g) := by
  dsimp only
  let g := (Model.faceCoefficient.{w} n).comp ((normalized (Model.simplex (n+1))).d (n+1) n).hom
  let t := LinearMap.toSpanSingleton F₂ _ (Model.topClass.{w} (n+1))
  have ht : t.comp g = LinearMap.id := by
    apply Model.top_class_ext
    change g (Model.topClass (n+1)) • Model.topClass (n+1) = Model.topClass (n+1)
    rw [show g (Model.topClass (n+1)) = 1 from Model.faceCoefficient_boundary n, one_smul]
  intro x y h
  change evaluateTensor g g x = evaluateTensor g g y at h
  have he : TensorProduct.map g g x = TensorProduct.map g g y :=
    (TensorProduct.lid F₂ F₂).injective h
  have h' := congrArg (TensorProduct.map t t) he
  simpa only [TensorProduct.map_map, ht, TensorProduct.map_id, LinearMap.id_apply] using h'

private theorem coherentDiagonal_top_model (n : ℕ) :
    coherentDiagonal.{w} n (Model.simplex n) n (Model.topClass n) ⟨(n,n),rfl⟩ =
      Model.topClass n ⊗ₜ[F₂] Model.topClass n := by
  induction n with
  | zero => exact higherDiagonal_top (Model.simplex 0) (Model.universal 0)
  | succ n ih =>
    let S := Model.simplex.{w} (n+1)
    let x := Model.topClass.{w} (n+1)
    let l := Model.faceCoefficient.{w} n
    let d := ((normalized S).d (n+1) n).hom
    let g := l.comp d
    apply top_eval_injective n
    change evaluateTensor g g _ = evaluateTensor g g (x ⊗ₜ[F₂] x)
    rw [top_tensor_eval coherentDiagonal coherentDiagonal_coherent n, evaluateTensor_tmul]
    have hg : g x = 1 := Model.faceCoefficient_boundary n
    rw [hg, one_mul]
    change evaluateTensor l l (coherentDiagonal n S n (d x) ⟨(n,n),rfl⟩) = _
    have hd : d x = ∑ j : Fin (n+2), chainClass S (Model.geometricFace n j) :=
      class_boundary S n (Model.universal (n+1))
    rw [hd, map_sum, Finset.sum_apply, map_sum]
    have ht := top_value_transport n (coherentDiagonal.{w} n) (coherentDiagonal_coherent.1 n) ih
    simp only [ht, evaluateTensor_tmul]
    change (∑ j : Fin (n+2), Model.faceCoefficient n
      (chainClass S (Model.geometricFace n j)) *
      Model.faceCoefficient n (chainClass S (Model.geometricFace n j))) = 1
    simp only [S, Model.faceCoefficient_face, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem coherentDiagonal_above (S : SSet.{w}) (n : ℕ) (s : S _⦋n⦌) (i : ℕ) (h : n < i) :
    coherentDiagonal i S n (chainClass S s) = 0 := by
  rw [operation_above i _ (coherentDiagonal_coherent.1 i) S n h]
  rfl

theorem coherentDiagonal_top (S : SSet.{w}) (n : ℕ) (s : S _⦋n⦌) :
    coherentDiagonal n S n (chainClass S s) ⟨(n,n),rfl⟩ =
      chainClass S s ⊗ₜ[F₂] chainClass S s :=
  top_value_transport n _ (coherentDiagonal_coherent.1 n) (coherentDiagonal_top_model n) S s

theorem coherentDiagonal_top_other (S : SSet.{w}) (n : ℕ) (s : S _⦋n⦌) (j : Split (n+n))
    (hj : j.val ≠ (n,n)) : coherentDiagonal n S n (chainClass S s) j = 0 := by
  let f : Model.simplex n ⟶ S := SSet.yonedaEquiv.symm s
  have hu : (normalizedMap f).f n (Model.topClass n) = chainClass S s := by
    rw [normalizedMap_class]
    exact congrArg (chainClass S) (SSet.yonedaEquiv.apply_symm_apply s)
  rw [← hu, ← coherentDiagonal_coherent.1 n f]
  change TensorProduct.map ((normalizedMap f).f j.val.1).hom ((normalizedMap f).f j.val.2).hom
    (coherentDiagonal n (Model.simplex n) n (Model.topClass n) j) = _
  rw [Model.total_top_model_off (coherentDiagonal n (Model.simplex n) n (Model.topClass n)) j hj,
    map_zero]

theorem existence : Specs.Expected.existence.{w} :=
  ⟨coherentDiagonal, coherentDiagonal_coherent, higherDiagonal_zero_isAlexanderWhitney,
    coherentDiagonal_above, coherentDiagonal_top, coherentDiagonal_top_other⟩

end JointGeometry.HigherDiagonals
