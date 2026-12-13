import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCechCup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCechAdjunctionShift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCechEvaluationShift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCechTensorShift
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup HomologicalComplex AlgebraicTopology SimplexCategory
open scoped Simplicial
open Functor.OplaxMonoidal Opposite
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace GeoVolumeTwo.Etale.CechCup
open Category CochainComplex
section
variable {D : Type*} [Category* D] [Abelian D] (K : ChainComplex D ℕ)
local notation "e" => ComplexShape.embeddingDownNat
abbrev atIx (n : ℕ) := K.extendXIso e (i := n) (i' := ix n) rfl

lemma realize_f (n : ℕ) {A : D} (x : K.X n ⟶ A) (hx : Closed K n x) :
    (realize K n x hx).f (ix n) =
      (atIx K n).hom ≫ x ≫ (singleObjXSelf (.up ℤ) (ix n) A).inv := by
  rw [realize, comp_f, extendMap_f _ e (i' := ix n) (i := n) rfl, extendSingleIso_hom_f, mkHomToSingle_f]
  simp [atIx]

lemma realize_map (n : ℕ) {A B : D} (x : K.X n ⟶ A) (hx : Closed K n x) (f : A ⟶ B)
    (h : Closed K n (x ≫ f)) :
    realize K n (x ≫ f) h = realize K n x hx ≫ (singleFunctor D (ix n)).map f := by
  apply to_single_hom_ext
  rw [comp_f, realize_f, realize_f]
  simp [singleFunctor, single_map_f_self]

lemma twoDegrees {L M : CochainComplex D ℤ} (i j : ℤ) (h : i + 1 = j)
    (x : L.X i ⟶ M.X i) (y : L.X j ⟶ M.X j)
    (hx : ∀ k, k+1=i → L.d k i ≫ x = 0)
    (hy : ∀ k, j+1=k → y ≫ M.d j k = 0)
    (hxy : x ≫ M.d i j = L.d i j ≫ y) :
    ∃ f : L ⟶ M, f.f i = x ∧ f.f j = y := by
  let v : ∀ k, L.X k ⟶ M.X k :=
    fun k => if a : k = i then a.symm ▸ x else if b : k = j then b.symm ▸ y else 0
  have vi : v i = x := by simp [v]
  have vj : v j = y := by simp [v, show j ≠ i by omega]
  have vz (k) (a : k ≠ i) (b : k ≠ j) : v k = 0 := by simp [v,a,b]
  refine ⟨⟨v, ?_⟩, vi, vj⟩
  intro a b hab
  change a + 1 = b at hab
  by_cases ha : a = i
  · subst a
    obtain rfl : b = j := by omega
    rw [vi, vj, hxy]
  by_cases hb : b = i
  · subst hb
    rw [vi, vz a ha (by omega), zero_comp, hx a hab]
  by_cases aj : a = j
  · subst a
    rw [vj, vz b hb (by omega), comp_zero, hy b hab]
  rw [vz a ha aj, vz b hb (by omega), comp_zero, zero_comp]

variable (E : ShortComplex D) (n : ℕ)
local notation "J" => E.map (singleFunctor D (ix n))
local notation "i₀" => ix (n+1)
local notation "i₁" => ix n

lemma boundary_unique (hE : E.ShortExact) : ∃! d, Boundary E n d := by
  have hJ : (J).ShortExact := hE.map_of_exact (single D (.up ℤ) (ix n))
  have := mappingCone.quasiIso_descShortComplex hJ
  let t := (mappingCone.fst (J).f).1.v i₀ i₁ (by unfold ix; omega) ≫
      (singleObjXSelf (.up ℤ) i₁ E.X₁).hom
  have ht : ∀ k, (ComplexShape.up ℤ).Rel k i₀ → (mappingCone (J).f).d k i₀ ≫ t = 0 := by
    intro k hk
    unfold t
    rw [mappingCone.d_fst_v_assoc _ _ _ _ hk]
    simp [singleFunctor]
  let p := mkHomToSingle t ht
  let u := DerivedCategory.Q.map (mappingCone.descShortComplex J)
  refine ⟨inv u ≫ DerivedCategory.Q.map p, ⟨p, by simp [p,t], IsIso.hom_inv_id_assoc _ _⟩, ?_⟩
  rintro d ⟨p', hp, hd⟩
  have hp' : p' = p := to_single_hom_ext (by rw [hp]; simp [p,t])
  rw [← cancel_epi u, IsIso.hom_inv_id_assoc, ← hp']
  exact hd

lemma boundary_compute {x : K.X n ⟶ E.X₃} (hx : Closed K n x)
    (y : K.X n ⟶ E.X₂) (hy : y ≫ E.g = x)
    (z : K.X (n+1) ⟶ E.X₁) (hz : Closed K (n+1) z)
    (hf : z ≫ E.f = K.d (n+1) n ≫ y)
    {d} (hd : Boundary E n d) :
    DerivedCategory.Q.map (realize K n x hx) ≫ d =
      DerivedCategory.Q.map (realize K (n+1) z hz) := by
  obtain ⟨p,hp,hd⟩ := hd
  have hi : i₀ + 1 = i₁ := by unfold ix; omega
  let a := (atIx K (n+1)).hom ≫ z ≫ (singleObjXSelf (.up ℤ) i₁ E.X₁).inv ≫
    (mappingCone.inl (J).f).v i₁ i₀ (by omega)
  let b := (atIx K n).hom ≫ y ≫ (singleObjXSelf (.up ℤ) i₁ E.X₂).inv ≫
    (mappingCone.inr (J).f).f i₁
  have ha : ∀ k, k+1=i₀ → (K.extend e).d k i₀ ≫ a = 0 := by
    intro k hk
    obtain rfl : k = ix (n+2) := by unfold ix at *; omega
    unfold a
    rw [extend_d_eq K e (i' := ix (n+2)) (j' := i₀) (i := n+2) (j := n+1) rfl rfl]
    simp [atIx, reassoc_of% (show K.d (n+2) (n+1) ≫ z = 0 from hz)]
  have hb : ∀ k, i₁+1=k → b ≫ (mappingCone (J).f).d i₁ k = 0 := by
    intro k hk
    unfold b
    simp only [assoc, mappingCone.inr_f_d]
    simp [singleFunctor]
  have hab : a ≫ (mappingCone (J).f).d i₀ i₁ = (K.extend e).d i₀ i₁ ≫ b := by
    unfold a b
    rw [extend_d_eq K e (i' := i₀) (j' := i₁) (i := n+1) (j := n) rfl rfl]
    simp only [assoc, mappingCone.inl_v_d (J).f i₁ i₀ (i₁+1) (by omega) (by omega)]
    simp [atIx, singleFunctor, single_map_f_self, reassoc_of% hf]
  obtain ⟨l,hl,hr⟩ := twoDegrees i₀ i₁ hi a b ha hb hab
  have left : l ≫ mappingCone.descShortComplex J = realize K n x hx := by
    apply to_single_hom_ext
    rw [comp_f, hr, realize_f]
    unfold b
    simp only [assoc, ← comp_f, mappingCone.inr_descShortComplex]
    simp [singleFunctor, single_map_f_self, reassoc_of% hy]
  have right : l ≫ p = realize K (n+1) z hz := by
    apply to_single_hom_ext
    rw [comp_f, hl, hp, realize_f]
    unfold a
    simp only [assoc, mappingCone.inl_v_fst_v_assoc _ _ _ hi, Iso.inv_hom_id_assoc]
  rw [← left, ← right, Functor.map_comp, Functor.map_comp, assoc, hd]

lemma lift_closed (hE : E.ShortExact) {x : K.X n ⟶ E.X₃} (hx : Closed K n x)
    (y : K.X n ⟶ E.X₂) (hy : y ≫ E.g = x) :
    ∃ (z : K.X (n+1) ⟶ E.X₁), Closed K (n+1) z ∧ z ≫ E.f = K.d (n+1) n ≫ y := by
  have := hE.mono_f
  have h : (K.d (n+1) n ≫ y) ≫ E.g = 0 := by rw [assoc, hy]; exact hx
  refine ⟨hE.exact.lift _ h, ?_, hE.exact.lift_f _ h⟩
  unfold Closed
  rw [← cancel_mono E.f, assoc, hE.exact.lift_f, zero_comp, d_comp_d_assoc, zero_comp]
end
open DerivedCategory.Plus
section
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
  (K : ChainComplex D ℕ) (ε : K.extend ComplexShape.embeddingDownNat ⟶ S (𝟙_ D) 0)
  [QuasiIso ε]

include ε in
lemma uniqueComparison (n : ℕ) (A : D) (x : K.X n ⟶ A) (hx : Closed K n x) :
    ∃! a : gen D 0 ⟶ Q.obj (singlePlus A (ix n)),
      DerivedCategory.Q.map ε ≫ a.hom = DerivedCategory.Q.map (realize K n x hx) := by
  let u := DerivedCategory.Q.map ε
  let v := DerivedCategory.Q.map (realize K n x hx)
  refine ⟨ObjectProperty.homMk (inv u ≫ v), IsIso.hom_inv_id_assoc _ _, ?_⟩
  intro b hb
  apply ObjectProperty.hom_ext
  change b.hom = inv u ≫ v
  rw [← cancel_epi u, IsIso.hom_inv_id_assoc]
  exact hb
end
open Category CochainComplex Preadditive
section
variable {D : Type*} [Category* D] [Abelian D] (E : ShortComplex D) (n : ℕ)
local notation "J" => E.map (CochainComplex.singleFunctor D (ix n))
local notation "i₀" => ix (n+1)
local notation "i₁" => ix n

/-- Conversion between the positive projection used with the alternating
Čech differential and Mathlib's third triangle arrow, defined by -fst. -/
lemma boundary_triangle (hE : E.ShortExact) {d} (hd : Boundary E n d) :
    d = -(DerivedCategory.triangleOfSESδ
      (hE.map_of_exact (single D (.up ℤ) i₁)) ≫
      (DerivedCategory.Q.commShiftIso 1).inv.app (S E.X₁ i₁) ≫
      DerivedCategory.Q.map (((CochainComplex.singleFunctors D).shiftIso 1 i₀ i₁
        (by unfold ix; omega)).hom.app E.X₁)) := by
  obtain ⟨p,hp,hd⟩ := hd
  have hJ : (J).ShortExact := hE.map_of_exact (single D (.up ℤ) i₁)
  have := mappingCone.quasiIso_descShortComplex hJ
  let t := ((CochainComplex.singleFunctors D).shiftIso 1 i₀ i₁
      (by unfold ix; omega)).hom.app E.X₁
  have he : p = -((mappingCone.triangle (J).f).mor₃ ≫ t) := by
    apply to_single_hom_ext
    rw [hp]
    change _ = -((_ ≫ t).f i₀)
    rw [comp_f]
    have hi : i₀ + 1 = i₁ := by unfold ix; omega
    have eq := mappingCone.id_X (J).f _ _ hi
    have hz := (isZero_single_obj_X (.up ℤ) i₁ E.X₂ i₀ (by omega)).eq_of_tgt
      ((mappingCone.snd (J).f).v i₀ i₀ (add_zero _)) 0
    rw [hz, zero_comp, add_zero] at eq
    have : Epi ((mappingCone.inl (J).f).v i₁ i₀ (by omega)) :=
      epi_of_epi_fac eq
    rw [← cancel_epi ((mappingCone.inl (J).f).v i₁ i₀ (show i₁ + (-1) = i₀ from by omega)),
      mappingCone.inl_v_fst_v_assoc _ _ _ hi, comp_neg, mappingCone.inl_v_triangle_mor₃_f_assoc,
      neg_comp, neg_neg]
    simp [singleObjXSelf, singleObjXIsoOfEq, shiftFunctorObjXIso, XIsoOfEq, t, CochainComplex.singleFunctors]
  rw [← cancel_epi (DerivedCategory.Q.map (mappingCone.descShortComplex J)), hd, he, Functor.map_neg,
    Functor.map_comp, comp_neg]
  erw [DerivedCategory.descShortComplex_triangleOfSESδ_assoc hJ, Iso.hom_inv_id_app_assoc (DerivedCategory.Q.commShiftIso (1 : ℤ))]
end
section
open Category
local notation "face" => SimplexCategory.δ
/-- The last initial face and first terminal face cancel at the shared vertex. -/
lemma faceSum {M : Type*} [AddCommGroup M] (p q n : ℕ) (h : p+q=n)
    (F : (⦋p⦌ ⟶ ⦋n+1⦌) → (⦋q⦌ ⟶ ⦋n+1⦌) → M) :
    (∑ i : Fin (n+2), (-1:ℤ)^i.val •
      F (front p q n h ≫ face i) (back p q n h ≫ face i)) =
    (∑ i : Fin (p+2), (-1:ℤ)^i.val • F (face i ≫ front (p+1) q (n+1) (by omega))
      (back (p+1) q (n+1) (by omega))) +
    (-1:ℤ)^p • ∑ i : Fin (q+2), (-1:ℤ)^i.val • F (front p (q+1) (n+1) (by omega))
      (face i ≫ back p (q+1) (n+1) (by omega)) := by
  let l := fun i : Fin (p+2) => F (face i ≫ front (p+1) q (n+1) (by omega))
      (back (p+1) q (n+1) (by omega))
  let r := fun i : Fin (q+2) => F (front p (q+1) (n+1) (by omega))
      (face i ≫ back p (q+1) (n+1) (by omega))
  let s := fun i : Fin (n+2) => F (front p q n h ≫ face i) (back p q n h ≫ face i)
  have sl (i : Fin (p+1)) : s ⟨i.val, by omega⟩ = l i.castSucc := by
    unfold s l
    congr 1
    · apply SimplexCategory.Hom.ext
      ext j
      change (Fin.succAbove (⟨i.val,_⟩ : Fin (n+2)) ⟨j.val,_⟩).val = (i.castSucc.succAbove j).val
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split <;> simp
    · apply SimplexCategory.Hom.ext
      ext j
      change (Fin.succAbove (⟨i.val,_⟩ : Fin (n+2)) ⟨p+j.val,_⟩).val = p+1+j.val
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
      simp; omega
  have sr (i : Fin (q+1)) : s ⟨p+1+i.val, by omega⟩ = r i.succ := by
    unfold s r
    congr 1
    · apply SimplexCategory.Hom.ext
      ext j
      change (Fin.succAbove (⟨p+1+i.val,_⟩ : Fin (n+2)) ⟨j.val,_⟩).val = j.val
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
      rfl
    · apply SimplexCategory.Hom.ext
      ext j
      change (Fin.succAbove (⟨p+1+i.val,_⟩ : Fin (n+2)) ⟨p+j.val,_⟩).val = p + (i.succ.succAbove j).val
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split <;> split <;> simp <;> omega
  have lr : l (Fin.last _) = r 0 := by
    unfold l r
    congr 1
    · apply SimplexCategory.Hom.ext
      ext j
      change ((Fin.last _).succAbove j).val = j.val
      simp
    · apply SimplexCategory.Hom.ext
      ext j
      change p+1+j.val = p + ((0 : Fin (q+2)).succAbove j).val
      simp; omega
  have splitSum (m : ℕ) (hm : p+1+(q+1)=m) (g : Fin m → M) :
      ∑ i, g i = (∑ i : Fin (p+1), g ⟨i.val, by omega⟩) +
        ∑ i : Fin (q+1), g ⟨p+1+i.val, by omega⟩ := by
    subst m
    exact Fin.sum_univ_add g
  change (∑ i, (-1:ℤ)^i.val • s i) = (∑ i, (-1:ℤ)^i.val • l i) + (-1:ℤ)^p • ∑ i, (-1:ℤ)^i.val • r i
  rw [splitSum _ (by omega), Fin.sum_univ_castSucc (fun i => (-1:ℤ)^i.val • l i),
    Fin.sum_univ_succ (fun i => (-1:ℤ)^i.val • r i), smul_add, Finset.smul_sum]
  simp only [sl, sr]
  simp only [lr, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ,
    pow_zero, one_smul, smul_smul, ← pow_add, show ∀ i, p+1+i=p+(i+1) by intro; omega]
  rw [pow_succ, mul_neg_one, neg_smul]
  abel
end
open Category Preadditive MonoidalPreadditive
section
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  (W : SimplicialObject D)
local notation "K" => Functor.obj (alternatingFaceMapComplex D) W
variable (diagMap : ∀ n : ℕ, W.obj (op ⦋n⦌) ⟶ W.obj (op ⦋n⦌) ⊗ W.obj (op ⦋n⦌))

def splitMap (p q n : ℕ) (h : p+q=n) :
    (K).X n ⟶ (K).X p ⊗ (K).X q :=
  diagMap n ≫ (W.map (front p q n h).op ⊗ₘ W.map (back p q n h).op)

def Copies : Prop := ∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌),
    W.map f.op ≫ diagMap m = diagMap n ≫ (W.map f.op ⊗ₘ W.map f.op)

lemma alt_d (n : ℕ) : (K).d (n+1) n =
    ∑ i : Fin (n+2), (-1:ℤ)^i.val • W.map (SimplexCategory.δ i).op := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
  rfl

lemma leibniz (hc : Copies W diagMap) (p q n : ℕ) (h : p+q=n) :
    (K).d (n+1) n ≫ splitMap W diagMap p q n h =
      (splitMap W diagMap (p+1) q (n+1) (by omega) ≫ ((K).d (p+1) p ▷ (K).X q)) +
      (-1:ℤ)^p • (splitMap W diagMap p (q+1) (n+1) (by omega) ≫ ((K).X p ◁ (K).d (q+1) q)) := by
  have l {A B C : D} (f : A ⟶ B) (k : ℤ) : (k • f) ▷ C = k • (f ▷ C) :=
    ((tensorRight C).mapAddHom.map_zsmul k f)
  have r {A B C : D} (f : A ⟶ B) (k : ℤ) : C ◁ (k • f) = k • (C ◁ f) :=
    ((tensorLeft C).mapAddHom.map_zsmul k f)
  rw [alt_d, alt_d, alt_d]
  simp only [sum_comp, sum_whiskerRight, whiskerLeft_sum, comp_sum, zsmul_comp, l, r, comp_zsmul]
  have H := faceSum p q n h (fun a b => diagMap (n+1) ≫ (W.map a.op ⊗ₘ W.map b.op))
  simp only [op_comp, Functor.map_comp] at H
  simp only [splitMap, assoc, reassoc_of% (show ∀ (m n : ℕ) (f : ⦋m⦌ ⟶ ⦋n⦌), W.map f.op ≫ diagMap m = diagMap n ≫ (W.map f.op ⊗ₘ W.map f.op) from hc), tensorHom_comp_tensorHom,
    tensorHom_comp_whiskerRight, tensorHom_comp_whiskerLeft]
  exact H
end
section
variable {M : Type*} [AddCommMonoid M]
def along (n : ℕ) (f : ∀ a b : ℕ, a+b=n → M) :=
  ∑ i ∈ Finset.antidiagonal n, if h : i.1+i.2=n then f i.1 i.2 h else 0

lemma along_succ (n : ℕ) (f g : ∀ a b : ℕ, a+b=n+1 → M)
    (hf : f 0 (n+1) (by omega) = 0) (hg : g (n+1) 0 rfl = 0) :
    along (n+1) (fun a b h => f a b h + g a b h) =
      along n (fun a b h => f (a+1) b (by omega) + g a (b+1) (by omega)) := by
  have plus (m : ℕ) (u v : ∀ a b : ℕ, a+b=m → M) :
      along m (fun a b h => u a b h + v a b h) = along m u + along m v := by
    unfold along
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  rw [plus _ f g, plus _ (fun a b (h : a+b=n) => f (a+1) b (by omega))
    (fun a b (h : a+b=n) => g a (b+1) (by omega))]
  unfold along
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ, dite_eq_left (by dsimp; omega), hf, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_antidiagonal.mp hi
    try dsimp
    rw [dite_eq_left (by omega), dite_eq_left this]
  · rw [Finset.Nat.sum_antidiagonal_succ', dite_eq_left (by dsimp), hg]
    simp only [zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_antidiagonal.mp hi
    rw [dite_eq_left (by omega), dite_eq_left this]
end
section
variable {D : Type*} [Category* D] [Abelian D] {K : ChainComplex D ℕ}
  {L : CochainComplex D ℤ}
local notation "e" => ComplexShape.embeddingDownNat

def piece (f : K.extend e ⟶ L) (p : ℕ) : K.X p ⟶ L.X (ix p) :=
  (atIx K p).inv ≫ f.f (ix p)

lemma piece_d (f : K.extend e ⟶ L) (p : ℕ) :
    piece f (p+1) ≫ L.d (ix (p+1)) (ix p) = K.d (p+1) p ≫ piece f p := by
  unfold piece
  rw [assoc, Hom.comm, extend_d_eq K e (i := p+1) (j := p) (i' := ix (p+1)) (j' := ix p) rfl rfl]
  simp [atIx]

lemma piece_zero (f : K.extend e ⟶ L) (j : ℤ) : piece f 0 ≫ L.d (ix 0) j = 0 := by
  unfold piece
  rw [assoc, Hom.comm, extend_d_from_eq_zero K e _ _ 0 (by simp [ix]) (by simp)]
  simp

lemma assemble (u : ∀ n : ℕ, K.X n ⟶ L.X (ix n))
    (hu : ∀ n, u (n+1) ≫ L.d (ix (n+1)) (ix n) = K.d (n+1) n ≫ u n)
    (hz : u 0 ≫ L.d (ix 0) 1 = 0) :
    ∃ f : K.extend e ⟶ L, ∀ n, piece f n = u n := by
  let v : ∀ i, (K.extend e).X i ⟶ L.X i := fun i =>
    if h : ix (-i).toNat = i then (K.extendXIso e (i := (-i).toNat) h).hom ≫
      u (-i).toNat ≫ (L.XIsoOfEq h).hom else 0
  have hv (n : ℕ) : v (ix n) = (atIx K n).hom ≫ u n := by
    have aux (m : ℕ) (hm : m=n) :
        (if h : ix m = ix n then (K.extendXIso e (i := m) h).hom ≫
          u m ≫ (L.XIsoOfEq h).hom else 0) = (atIx K n).hom ≫ u n := by
      subst m
      simp [atIx]
    exact aux _ (by simp [ix])
  refine ⟨⟨v,?_⟩, fun n => ?_⟩
  · intro i j hij
    change i+1=j at hij
    by_cases hi : 0 < i
    · exact (isZero_extend_X K e i (fun a => by simp; omega)).eq_of_src _ _
    obtain ⟨n,rfl⟩ : ∃ n, ix n = i := ⟨(-i).toNat, by unfold ix; omega⟩
    cases n with
    | zero =>
      obtain rfl : j = 1 := by simp [ix] at hij; omega
      rw [hv, assoc, hz, extend_d_from_eq_zero K e _ _ 0 (by simp [ix]) (by simp), zero_comp, comp_zero]
    | succ n =>
      have hj : j = ix n := by unfold ix at *; omega
      subst hj
      rw [hv, hv, assoc, hu, extend_d_eq K e (i := n+1) (j := n) (i' := ix (n+1)) (j' := ix n) rfl rfl]
      simp [atIx]
  · change (atIx K n).inv ≫ v (ix n) = _
    rw [hv, Iso.inv_hom_id_assoc]
end
section
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [HasCoproducts.{0} D] (W : SimplicialObject D)
    (c : ∀ n : ℕ, W.obj (op ⦋n⦌) ⟶ W.obj (op ⦋n⦌) ⊗ W.obj (op ⦋n⦌))
local notation "K" => Functor.obj (alternatingFaceMapComplex D) W
local notation "e" => ComplexShape.embeddingDownNat
variable {L M : CochainComplex D ℤ}
    (f : ((alternatingFaceMapComplex D).obj W).extend e ⟶ L)
    (g : ((alternatingFaceMapComplex D).obj W).extend e ⟶ M)
local notation "T" => HomologicalComplex.tensorObj L M

def component (n p q : ℕ) (h : p+q=n) : (K).X n ⟶ (T).X (ix n) :=
  splitMap W c p q n h ≫ (piece f p ⊗ₘ piece g q) ≫
    ιTensorObj L M (ix p) (ix q) (ix n) (by unfold ix; omega)

def stepL (n p q : ℕ) (h : p+q=n+1) (i : ℤ) (hi : ix p + 1 = i) :
    (K).X (n+1) ⟶ (T).X (ix n) :=
  splitMap W c p q (n+1) h ≫ ((piece f p ≫ L.d (ix p) i) ⊗ₘ piece g q) ≫
    ιTensorObj L M i (ix q) (ix n) (by unfold ix at *; omega)

def stepR (n p q : ℕ) (h : p+q=n+1) (j : ℤ) (hj : ix q + 1 = j) :
    (K).X (n+1) ⟶ (T).X (ix n) :=
  (-1:ℤ)^p • (splitMap W c p q (n+1) h ≫ (piece f p ⊗ₘ (piece g q ≫ M.d (ix q) j)) ≫
    ιTensorObj L M (ix p) j (ix n) (by unfold ix at *; omega))

lemma component_d (n p q : ℕ) (h : p+q=n+1) :
    component W c f g (n+1) p q h ≫ (T).d (ix (n+1)) (ix n) =
      stepL W c f g n p q h _ rfl + stepR W c f g n p q h _ rfl := by
  have hd (k : ℤ) (hk : ix (n+1) + 1 = k) :
      ιTensorObj L M (ix p) (ix q) (ix (n+1)) (by unfold ix; omega) ≫ (T).d (ix (n+1)) k =
      (L.d (ix p) (ix p+1) ▷ M.X (ix q) ≫
        ιTensorObj L M (ix p+1) (ix q) k (by unfold ix at *; omega)) +
      (-1:ℤ)^p • (L.X (ix p) ◁ M.d (ix q) (ix q+1) ≫
        ιTensorObj L M (ix p) (ix q+1) k (by unfold ix at *; omega)) := by
    subst k
    rw [Cup.ι_diff]
    have hs : ((ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (ix p,ix q)) : ℤ) = (-1:ℤ)^p := by
      change ((ix p).negOnePow : ℤ) = _
      rw [ix, Int.negOnePow_neg, Int.coe_negOnePow_natCast]
    rw [← hs]
    change (1:ℤˣ) • _ + _ = _
    rw [one_smul]
    rfl
  rw [component, assoc, assoc, hd _ (by unfold ix; omega)]
  simp only [stepL, stepR, comp_add, comp_zsmul, tensorHom_comp_whiskerRight_assoc,
    tensorHom_comp_whiskerLeft_assoc]

lemma d_component (hc : Copies W c) (n p q : ℕ) (h : p+q=n) :
    (K).d (n+1) n ≫ component W c f g n p q h =
      stepL W c f g n (p+1) q (by omega) _ rfl +
      stepR W c f g n p (q+1) (by omega) _ rfl := by
  have el (k : ℤ) (hk : ix (p+1)+1=k) :
      stepL W c f g n (p+1) q (by omega) k hk =
      stepL W c f g n (p+1) q (by omega) _ rfl := by subst k; rfl
  have er (k : ℤ) (hk : ix (q+1)+1=k) :
      stepR W c f g n p (q+1) (by omega) k hk =
      stepR W c f g n p (q+1) (by omega) _ rfl := by subst k; rfl
  rw [← el (ix p) (by unfold ix; omega), ← er (ix q) (by unfold ix; omega),
    component, ← assoc, leibniz W c hc]
  simp only [stepL, stepR, piece_d, add_comp, zsmul_comp, assoc,
    whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]

/-- The Alexander–Whitney diagonal followed by two maps of complexes.
Only the target tensor will need to be bounded below. -/
lemma assembled (hc : Copies W c) :
    ∃ d : (K).extend e ⟶ T, ∀ n, piece d n = along n (component W c f g n) := by
  apply assemble
  · intro n
    let l := fun p q (h : p+q=n+1) => stepL W c f g n p q h _ rfl
    let r := fun p q (h : p+q=n+1) => stepR W c f g n p q h _ rfl
    have hl : l 0 (n+1) (by omega) = 0 := by simp [l,stepL,piece_zero]
    have hr : r (n+1) 0 rfl = 0 := by simp [r,stepR,piece_zero]
    refine Eq.trans ?_ ((along_succ n l r hl hr).trans ?_)
    · rw [along, sum_comp, along]
      apply Finset.sum_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_antidiagonal.mp hi), dite_eq_left (Finset.mem_antidiagonal.mp hi)]
      exact component_d W c f g _ _ _ _
    · rw [along, along, comp_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [dite_eq_left (Finset.mem_antidiagonal.mp hi), dite_eq_left (Finset.mem_antidiagonal.mp hi)]
      exact (d_component W c f g hc _ _ _ _).symm
  · simp only [along, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, dite_true,
      component, assoc]
    have hz : ix 0 + 1 = (1:ℤ) := by simp [ix]
    generalize ht : (1:ℤ) = k
    rw [← show ix 0 + 1 = k by omega, Cup.ι_diff]
    simp only [comp_add, Linear.comp_units_smul, tensorHom_comp_whiskerRight_assoc,
      tensorHom_comp_whiskerLeft_assoc, piece_zero]
    simp
end
open private ι_tensorAll tensorAll from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
section
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [HasCoproducts.{0} D] (W : SimplicialObject D)
    (c : ∀ n : ℕ, W.obj (op ⦋n⦌) ⟶ W.obj (op ⦋n⦌) ⊗ W.obj (op ⦋n⦌))
local notation "K" => Functor.obj (alternatingFaceMapComplex D) W
local notation "e" => ComplexShape.embeddingDownNat
variable {L M : CochainComplex D ℤ}
    (f : ((alternatingFaceMapComplex D).obj W).extend e ⟶ L)
    (g : ((alternatingFaceMapComplex D).obj W).extend e ⟶ M)
    {A B C : D} {p q n : ℕ}

/-- Postcomposition with maps to singles selects one summand of the diagonal. -/
lemma post (d : (K).extend e ⟶ HomologicalComplex.tensorObj L M)
    (hd : ∀ m, piece d m = along m (component W c f g m))
    (h : p+q=n) (a : L ⟶ S A (ix p)) (b : M ⟶ S B (ix q))
    (v : (K).extend e ⟶ S C (ix n))
    (w : S C (ix n) ⟶ HomologicalComplex.tensorObj (S A (ix p)) (S B (ix q)))
    (hw : splitMap W c p q n h ≫
        ((piece f p ≫ a.f (ix p)) ⊗ₘ (piece g q ≫ b.f (ix q))) ≫
        ιTensorObj _ _ (ix p) (ix q) (ix n) (by unfold ix; omega) =
        piece v n ≫ w.f (ix n)) :
    d ≫ (tensorAll D).map (X := (L,M)) (Y := (S A (ix p),S B (ix q))) (a,b) = v ≫ w := by
  ext i : 1
  by_cases hi : 0 < i
  · exact (isZero_extend_X _ e i (fun j => by simp; omega)).eq_of_src _ _
  obtain ⟨m,rfl⟩ : ∃ m, ix m = i := ⟨(-i).toNat, by unfold ix; omega⟩
  rw [comp_f, comp_f, ← cancel_epi (atIx (K) m).inv, ← assoc, ← assoc _ (v.f _)]
  change piece d m ≫ _ = piece v m ≫ _
  rw [hd, along, sum_comp]
  have z (i : ℕ × ℕ) (hi : i ∈ Finset.antidiagonal m) (hne : i ≠ (p,q)) :
      (if h : i.1+i.2=m then component W c f g m i.1 i.2 h else 0) ≫
        ((tensorAll D).map (X := (L,M)) (Y := (S A (ix p),S B (ix q))) (a,b)).f (ix m) = 0 := by
    rw [dite_eq_left (Finset.mem_antidiagonal.mp hi), component, assoc, assoc, ι_tensorAll,
      tensorHom_comp_tensorHom_assoc]
    by_cases hj : i.1 = p
    · have hb : ix i.2 ≠ ix q := by unfold ix; intro he; apply hne; ext <;> simp <;> omega
      rw [(isZero_single_obj_X (.up ℤ) (ix q) B _ hb).eq_of_tgt (b.f _) 0]
      simp
    · have ha : ix i.1 ≠ ix p := by unfold ix; omega
      rw [(isZero_single_obj_X (.up ℤ) (ix p) A _ ha).eq_of_tgt (a.f _) 0]
      simp
  by_cases hm : m = n
  · subst m
    rw [Finset.sum_eq_single_of_mem (p,q) (Finset.mem_antidiagonal.mpr h) z,
      dite_eq_left h, component, assoc, assoc, ι_tensorAll, tensorHom_comp_tensorHom_assoc]
    exact hw
  · have hv := (isZero_single_obj_X (.up ℤ) (ix n) C (ix m) (by unfold ix; omega)).eq_of_tgt
      (piece v m) 0
    rw [hv, zero_comp]
    apply Finset.sum_eq_zero
    intro i hi
    apply z i hi
    rintro rfl
    exact hm ((Finset.mem_antidiagonal.mp hi).symm.trans h)
end
open DerivedCategory.Plus Category
section
variable {D : Type*} [Category* D] [Abelian D] {K : CochainComplex D ℤ}
variable [MonoidalCategory D] [MonoidalPreadditive D] [HasCoproducts.{0} D]
  (T : Descent D)
local notation "Q₀" => DerivedCategory.Q
variable {X Y X' Y' : CochainComplex.Plus D}

def pack (d : K ⟶ HomologicalComplex.tensorObj X.obj Y.obj) :
    (Q₀).obj K ⟶ (T.derived.obj (Q.obj X, Q.obj Y)).obj :=
  (Q₀).map (d ≫ T.total.inv.app (X,Y)) ≫ (T.comparison.inv.app (X,Y)).hom

lemma pack_natural (d : K ⟶ HomologicalComplex.tensorObj X.obj Y.obj)
    (a : X ⟶ X') (b : Y ⟶ Y') :
    pack T (X := X) (Y := Y) d ≫
      (T.derived.map (X := (Q.obj X,Q.obj Y)) (Y := (Q.obj X',Q.obj Y'))
        (Q.map a, Q.map b)).hom =
    pack T (X := X') (Y := Y') (d ≫ (totalTensor D).map (X := (X,Y)) (Y := (X',Y')) (a,b)) := by
  have hc := T.comparison.inv.naturality (X := (X,Y)) (Y := (X',Y')) (a,b)
  have ht := T.total.inv.naturality (X := (X,Y)) (Y := (X',Y')) (a,b)
  simp only [Functor.comp_map, Functor.prod_map] at hc ht
  unfold pack
  erw [assoc, ← ObjectProperty.FullSubcategory.comp_hom, ← hc, ObjectProperty.FullSubcategory.comp_hom, assoc, ht]
  change (Q₀).map _ ≫ (Q₀).map _ ≫ _ = _
  rw [← (Q₀).map_comp_assoc, assoc]

/-- Truncate the resolution low enough to retain both maps of the roof. -/
lemma boundedRoof {U : D} (ε : K ⟶ S U 0) [QuasiIso ε]
    {A : D} (n : ℕ) (x : K ⟶ S A (ix n))
    (a : Q.obj (singlePlus U 0) ⟶ Q.obj (singlePlus A (ix n)))
    (ha : (Q₀).map ε ≫ a.hom = (Q₀).map x) :
    ∃ (X : CochainComplex.Plus D) (f : K ⟶ X.obj)
      (s : X ⟶ singlePlus U 0) (v : X ⟶ singlePlus A (ix n)),
      f ≫ s.hom = ε ∧ f ≫ v.hom = x ∧ Q.map s ≫ a = Q.map v := by
  let m := ix n
  let X : CochainComplex.Plus D := ⟨K.truncGE m, m, inferInstance⟩
  have h0 : (S U 0).IsStrictlyGE m := CochainComplex.isStrictlyGE_of_ge _ _ 0
    (by unfold m ix; omega)
  have h1 : IsIso ((S U 0).πTruncGE m) := (CochainComplex.isIso_πTruncGE_iff _ _).2 h0
  have h2 : IsIso ((S A m).πTruncGE m) := (CochainComplex.isIso_πTruncGE_iff _ _).2
    (by infer_instance)
  have hf : QuasiIso (K.πTruncGE m) := (CochainComplex.quasiIso_πTruncGE_iff _ _).2
    ((isSupported_iff_of_quasiIso ε _).2 (by infer_instance))
  let s := CochainComplex.truncGEMap ε m ≫ inv ((S U 0).πTruncGE m)
  let v := CochainComplex.truncGEMap x m ≫ inv ((S A m).πTruncGE m)
  have hs : K.πTruncGE m ≫ s = ε := by simp [s]
  have hv : K.πTruncGE m ≫ v = x := by simp [v]
  refine ⟨X, K.πTruncGE m, ObjectProperty.homMk s, ObjectProperty.homMk v, hs, hv, ?_⟩
  apply ObjectProperty.hom_ext
  change (Q₀).map s ≫ a.hom = (Q₀).map v
  rw [← cancel_epi ((Q₀).map (K.πTruncGE m)), ← (Q₀).map_comp_assoc, ← (Q₀).map_comp, hs, hv, ha]

lemma roofProduct (ε : K ⟶ S (𝟙_ D) 0) [QuasiIso ε]
    {A B : D} (p q n : ℕ) (h : p+q=n)
    (z : K ⟶ S (A ⊗ B) (ix n))
    (a : gen D 0 ⟶ Q.obj (singlePlus A (ix p)))
    (b : gen D 0 ⟶ Q.obj (singlePlus B (ix q)))
    (c : gen D 0 ⟶ Q.obj (singlePlus (A ⊗ B) (ix n)))
    (hc : (Q₀).map ε ≫ c.hom = (Q₀).map z)
    (d : K ⟶ HomologicalComplex.tensorObj X.obj Y.obj)
    (s : X ⟶ singlePlus (𝟙_ D) 0) (t : Y ⟶ singlePlus (𝟙_ D) 0)
    (v : X ⟶ singlePlus A (ix p)) (w : Y ⟶ singlePlus B (ix q))
    (ha : Q.map s ≫ a = Q.map v) (hb : Q.map t ≫ b = Q.map w)
    (h₀ : d ≫ (totalTensor D).map (X := (X,Y))
      (Y := (singlePlus (𝟙_ D) 0, singlePlus (𝟙_ D) 0)) (s,t) = ε ≫ Cup.insert D 0 0)
    (h₁ : d ≫ (totalTensor D).map (X := (X,Y))
      (Y := (singlePlus A (ix p), singlePlus B (ix q))) (v,w) = z ≫ insertPair A B p q n h) :
    c ≫ targetMap T A B p q n h = Classes.multiply T a b := by
  have e₀ := pack_natural T d s t
  have e₁ := pack_natural T d v w
  rw [h₀] at e₀
  rw [h₁] at e₁
  have hpack : pack T (X := singlePlus (𝟙_ D) 0) (Y := singlePlus (𝟙_ D) 0)
      (ε ≫ Cup.insert D 0 0) = (Q₀).map ε ≫ (Cup.delta D T 0 0).hom := by
    rw [pack, assoc, Functor.map_comp, assoc]
    rfl
  rw [hpack] at e₀
  have hpack' : pack T (X := singlePlus A (ix p)) (Y := singlePlus B (ix q))
      (z ≫ insertPair A B p q n h) = (Q₀).map z ≫ (targetMap T A B p q n h).hom := by
    rw [pack, assoc, Functor.map_comp, assoc]
    rfl
  rw [hpack'] at e₁
  apply ObjectProperty.hom_ext
  rw [Classes.multiply, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    ← cancel_epi ((Q₀).map ε), ← assoc, hc, ← e₁, ← assoc, ← e₀, assoc,
    ← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp]
  have hp : (show (Q.obj X,Q.obj Y) ⟶ (gen D 0, gen D 0) from (Q.map s,Q.map t)) ≫
      (show (gen D 0, gen D 0) ⟶ (Q.obj (singlePlus A (ix p)),Q.obj (singlePlus B (ix q)))
        from (a,b)) = (Q.map v,Q.map w) := by
    change (Q.map s ≫ a,Q.map t ≫ b) = _
    rw [ha,hb]
  erw [hp]
end
section
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
    [HasCoproducts.{0} D] (W : SimplicialObject D)
    (c : ∀ n : ℕ, W.obj (op ⦋n⦌) ⟶ W.obj (op ⦋n⦌) ⊗ W.obj (op ⦋n⦌))
local notation "K" => Functor.obj (alternatingFaceMapComplex D) W
local notation "e" => ComplexShape.embeddingDownNat
lemma piece_comp {K' : ChainComplex D ℕ} {X Y : CochainComplex D ℤ}
    {f : K'.extend e ⟶ X} {v : K'.extend e ⟶ Y} {s : X ⟶ Y} (h : f ≫ s = v) (n : ℕ) :
    piece f n ≫ s.f (ix n) = piece v n := by
  subst v
  rw [piece,piece,comp_f,assoc]

lemma piece_realize (n : ℕ) {A : D} (x : (K).X n ⟶ A) (hx : Closed K n x) :
    piece (realize K n x hx) n = x ≫ (singleObjXSelf (.up ℤ) (ix n) A).inv := by
  rw [piece, realize_f, Iso.inv_hom_id_assoc]

lemma splitZero : splitMap W c 0 0 0 rfl = c 0 := by
  have hf : front 0 0 0 rfl = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext_zero_left _ _ (by rfl)
  have hb : back 0 0 0 rfl = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext_zero_left _ _ (by rfl)
  simp [splitMap,hf,hb]

lemma awClass (T : Descent D) (hd : Copies W c)
    (ε : (K).extend e ⟶ S (𝟙_ D) 0) [QuasiIso ε]
    (u : (K).X 0 ⟶ 𝟙_ D)
    (hu : piece ε 0 = u ≫ (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv)
    (hc : c 0 ≫ (u ⊗ₘ u) = u ≫ (λ_ (𝟙_ D)).inv)
    (p q n : ℕ) (h : p+q=n) {A B : D} (x : (K).X p ⟶ A) (y : (K).X q ⟶ B)
    (hx : Closed K p x) (hy : Closed K q y)
    (a : gen D 0 ⟶ Q.obj (singlePlus A (ix p)))
    (b : gen D 0 ⟶ Q.obj (singlePlus B (ix q)))
    (ha : DerivedCategory.Q.map ε ≫ a.hom = DerivedCategory.Q.map (realize K p x hx))
    (hb : DerivedCategory.Q.map ε ≫ b.hom = DerivedCategory.Q.map (realize K q y hy)) :
    ∃ (hz : Closed K n (splitMap W c p q n h ≫ (x ⊗ₘ y)))
      (z : gen D 0 ⟶ Q.obj (singlePlus (A ⊗ B) (ix n))),
      DerivedCategory.Q.map ε ≫ z.hom =
        DerivedCategory.Q.map (realize K n (splitMap W c p q n h ≫ (x ⊗ₘ y)) hz) ∧
      z ≫ targetMap T A B p q n h = Classes.multiply T a b := by
  have hz : Closed K n (splitMap W c p q n h ≫ (x ⊗ₘ y)) := by
    unfold Closed at *
    rw [← assoc, leibniz W c hd]
    simp only [add_comp, zsmul_comp, assoc, whiskerRight_comp_tensorHom, whiskerLeft_comp_tensorHom, hx, hy]
    simp
  obtain ⟨z, hz', _⟩ := uniqueComparison K ε n _ _ hz
  refine ⟨hz,z,hz',?_⟩
  obtain ⟨X,f,s,v,hs,hv,ha'⟩ := boundedRoof ε p _ a ha
  obtain ⟨Y,g,t,w,ht,hw,hb'⟩ := boundedRoof ε q _ b hb
  obtain ⟨d,hd'⟩ := assembled W c f g hd
  refine roofProduct T ε p q n h _ a b z hz' d s t v w ha' hb' ?_ ?_
  · apply post W c f g d hd' (p := 0) (q := 0) (n := 0) rfl (A := 𝟙_ D)
      (B := 𝟙_ D) (C := 𝟙_ D) s.hom t.hom ε (Cup.insert D 0 0)
    rw [piece_comp hs, piece_comp ht, hu, splitZero]
    erw [Cup.insert, mkHomFromSingle_f, assoc, Iso.inv_hom_id_assoc]
    erw [← tensorHom_comp_tensorHom, assoc _ _ (ιTensorObj ..), ← assoc _ (u ⊗ₘ u), hc, assoc]
    rfl
  · apply post W c f g d hd' h (A := A) (B := B) (C := A ⊗ B) v.hom w.hom
      (realize K n _ hz) (insertPair A B p q n h)
    rw [piece_comp hv, piece_comp hw, piece_realize, piece_realize, piece_realize]
    simp only [insertPair, mkHomFromSingle_f, assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom_assoc]
end
section
open CartesianMonoidalCategory Category
variable {C D : Type*} [Category* C] [CartesianMonoidalCategory C] [Category* D]
  [MonoidalCategory D] (F : C ⥤ D) [F.OplaxMonoidal]

def duplicate (Y : C) := F.map (lift (𝟙 Y) (𝟙 Y)) ≫ Functor.OplaxMonoidal.δ F Y Y

@[reassoc]
lemma duplicate_natural {Y Z : C} (f : Y ⟶ Z) :
    F.map f ≫ duplicate F Z = duplicate F Y ≫ (F.map f ⊗ₘ F.map f) := by
  rw [duplicate, duplicate, assoc, δ_natural, ← F.map_comp_assoc, ← F.map_comp_assoc,
    comp_lift, lift_map]
  simp

lemma duplicate_unit (Y : C) :
    duplicate F Y ≫ ((F.map (toUnit Y) ≫ η F) ⊗ₘ (F.map (toUnit Y) ≫ η F)) =
      (F.map (toUnit Y) ≫ η F) ≫ (λ_ (𝟙_ D)).inv := by
  have h : lift (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = (λ_ (𝟙_ C)).inv := by
    ext
  rw [← tensorHom_comp_tensorHom, ← assoc, ← duplicate_natural, assoc, assoc,
    leftUnitor_inv_naturality (η F), Functor.OplaxMonoidal.left_unitality,
    duplicate, h, tensorHom_def, assoc, assoc, assoc]
end
attribute [local instance] Cech.coproducts
section
variable {X : Scheme.{u}} (R : Type u) [Field R] [Finite R] {U : X.Etale}
  {ι : Type u} (V : ι → Over U)
local notation "D" => ModSheaf X R

lemma aug_quasiIso (ht : IsTerminal U) (hv : Cech.Covers V) : QuasiIso (aug R V) := by
  have hy := IsTerminal.isTerminalObj yoneda U ht
  have hu := CartesianMonoidalCategory.isTerminalTensorUnit (C := X.Etaleᵒᵖ ⥤ Type u)
  have hi : IsIso (CartesianMonoidalCategory.toUnit (yoneda.obj U)) := by
    rw [hu.hom_ext (CartesianMonoidalCategory.toUnit (yoneda.obj U)) (hy.uniqueUpToIso hu).hom]
    infer_instance
  have he : QuasiIso (AlternatingFaceMapComplex.ε.app (N R V)) := EtaCech.chainsMod R X V hv
  unfold aug
  infer_instance

lemma comparison (ht : IsTerminal U) (hv : Cech.Covers V) :
    Specs.GeoVolumeTwo.EtaCechCup.comparison X R V := by
  have ha := aug_quasiIso R V ht hv
  refine ⟨ha, fun n => ?_, fun n A x hx => ⟨uniqueComparison (P R V) (aug R V) n A x hx, ?_⟩⟩
  · have t := EtaCup.tensorExact X R ((P R V).X n)
    exact ⟨t.1, t.2.2.1⟩
  · intro a h B f
    have hf : Closed (P R V) n (x ≫ f) := by rw [Closed, ← assoc, hx, zero_comp]
    refine ⟨hf, ?_⟩
    change DerivedCategory.Q.map (aug R V) ≫ a.hom ≫
      DerivedCategory.Q.map ((CochainComplex.singleFunctor D (ix n)).map f) = _
    rw [← assoc, show DerivedCategory.Q.map (aug R V) ≫ a.hom = _ from h,
      realize_map _ n x hx f hf, Functor.map_comp]

lemma connecting : Specs.GeoVolumeTwo.EtaCechCup.connecting X R V := by
  intro E hE n
  refine ⟨boundary_unique E n hE, ?_⟩
  intro d hd x hx a ha y hy
  obtain ⟨z,hz,hf⟩ := lift_closed (P R V) E n hE hx y hy
  refine ⟨z,hz,hf,?_⟩
  change DerivedCategory.Q.map (aug R V) ≫ a.hom ≫ d = _
  rw [← assoc, show DerivedCategory.Q.map (aug R V) ≫ a.hom = _ from ha,
    boundary_compute _ E n hx y hy z hz hf hd]
end
section
variable {X : Scheme.{u}} (R : Type u) [Field R] {U : X.Etale}
  {ι : Type u} (V : ι → Over U)
local notation "D" => ModSheaf X R
local notation "F" => lin R X
local notation "j" n => Sigma.ι (EtaCech.summands V (ModuleCat.free R) n)

@[reassoc]
lemma copy_on (n : ℕ) (a : Fin (n+1) → ι) :
    (j n) a ≫ copySimplex R V n = duplicate F (yoneda.obj (Cech.intersection V n a)) ≫ ((j n) a ⊗ₘ (j n) a) := by
  unfold copySimplex duplicate
  erw [Sigma.ι_comp_desc, assoc]
  rfl

lemma copy_maps : Copies (N R V).left (copySimplex R V) := by
  intro m n f
  have : (ModuleCat.free R).IsLeftAdjoint := (ModuleCat.adj R).isLeftAdjoint
  have hj (a : Fin (n+1) → ι) :
      (j n) a ≫ (N R V).left.map f.op =
        (F).map (yoneda.map (EtaCech.face V f.op a).left) ≫ (j m) (a ∘ f.toOrderHom) :=
    EtaCech.chain_ι V (ModuleCat.free R) f.op a
  apply Sigma.hom_ext
  intro a
  erw [← assoc, hj, assoc, copy_on, duplicate_natural_assoc, copy_on_assoc,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hj]

lemma aug_piece :
    piece (aug R V) 0 =
      (N R V).hom.app (op ⦋0⦌) ≫ (F).map (CartesianMonoidalCategory.toUnit (yoneda.obj U)) ≫
        η F ≫ (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv := by
  unfold piece aug
  simp only [ix, comp_f]
  erw [extendMap_f _ ComplexShape.embeddingDownNat (i := 0) (i' := 0) (by simp),
    extendSingleIso_hom_f, AlternatingFaceMapComplex.ε_app_f_zero]
  simp [atIx, ix, CochainComplex.singleFunctor, single_map_f_self]

def weight : (P R V).X 0 ⟶ 𝟙_ D :=
  (N R V).hom.app (op ⦋0⦌) ≫ (F).map (CartesianMonoidalCategory.toUnit (yoneda.obj U)) ≫ η F

lemma weight_on (a : Fin (0+1) → ι) :
    (j 0) a ≫ weight R V =
      (F).map (CartesianMonoidalCategory.toUnit (yoneda.obj (Cech.intersection V 0 a))) ≫ η F := by
  let k := (∏ᶜ (V ∘ a) : Over U).hom
  have h : (j 0) a ≫ (N R V).hom.app (op ⦋0⦌) = (F).map (yoneda.map k) := by
    dsimp only [N,Cech.chains]
    erw [Sigma.ι_comp_desc]
    rfl
  rw [weight, ← assoc, h, ← Functor.map_comp_assoc]
  congr 2

lemma weight_copy : copySimplex R V 0 ≫ (weight R V ⊗ₘ weight R V) =
    weight R V ≫ (λ_ (𝟙_ D)).inv := by
  apply Sigma.hom_ext
  intro a
  erw [copy_on_assoc, tensorHom_comp_tensorHom, ← assoc ((j 0) a) (weight R V), weight_on]
  exact duplicate_unit _ _
end
section
variable {X : Scheme.{u}} (R : Type u) [Field R] [Finite R] {U : X.Etale}
  {ι : Type u} (V : ι → Over U)
local notation "D" => ModSheaf X R

lemma product (ht : IsTerminal U) (hv : Cech.Covers V)
    [MonoidalPreadditive D] [HasCoproducts.{0} D] (T : Descent D) :
    Specs.GeoVolumeTwo.EtaCechCup.product X R V T := by
  have ha := aug_quasiIso R V ht hv
  have hu : piece (aug R V) 0 = weight R V ≫ (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv := by
    rw [aug_piece, weight, assoc, assoc]
  intro p q n h A B x y hx hy a b h₁ h₂
  have H : aw R V p q n h x y = splitMap (N R V).left (copySimplex R V) p q n h ≫ (x ⊗ₘ y) := by
    rw [aw, splitMap, assoc, tensorHom_comp_tensorHom]
  rw [H]
  exact awClass (N R V).left (copySimplex R V) T (copy_maps R V) (aug R V) (weight R V)
    hu (weight_copy R V) p q n h x y hx hy a b h₁ h₂
end
end GeoVolumeTwo.Etale.CechCup

namespace GeoVolumeTwo.EtaCechCup
open GeoVolumeTwo.Etale.CechCup

theorem roofs : Specs.GeoVolumeTwo.EtaCechCup.roofs.{u} := by
  intro X R _ _ U ht ι V hv
  refine ⟨CechCup.comparison R V ht hv, CechCup.connecting R V, ?_⟩
  intro mp cp T
  exact CechCup.product R V ht hv T

end GeoVolumeTwo.EtaCechCup

namespace GeoVolumeTwo.Etale.CechCup
open Category DerivedCategory.Plus
section
variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasCoproducts.{0} D] (A B : D)

lemma pair_ext {k : ℤ} {Y : D}
    {f g : (HomologicalComplex.tensorObj (S A 0) (S B 0)).X k ⟶ Y}
    (h : ∀ hk : 0 + 0 = k, ιTensorObj (S A 0) (S B 0) 0 0 k hk ≫ f =
      ιTensorObj (S A 0) (S B 0) 0 0 k hk ≫ g) : f = g := by
  apply mapBifunctor.hom_ext
  intro i j hij
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j; exact h hij
    exact ((tensorLeft _).map_isZero (isZero_single_obj_X (.up ℤ) 0 B j hj)).eq_of_src _ _
  exact ((tensorRight _).map_isZero (isZero_single_obj_X (.up ℤ) 0 A i hi)).eq_of_src _ _

lemma pair_iso : IsIso (insertPair A B 0 0 0 rfl) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ ?_
  intro k
  by_cases hk : k = 0
  · subst k
    have hi : IsIso (ιTensorObj (S A 0) (S B 0) 0 0 0 rfl) := by
      let v : (HomologicalComplex.tensorObj (S A 0) (S B 0)).X 0 ⟶
          (S A 0).X 0 ⊗ (S B 0).X 0 :=
        mapBifunctorDesc fun i j _ =>
          if hi : i = 0 then if hj : j = 0 then
            eqToHom (by subst i; subst j; rfl) else 0 else 0
      have hv : ιTensorObj (S A 0) (S B 0) 0 0 0 rfl ≫ v = 𝟙 _ := by
        simp [v, ιTensorObj]
      refine ⟨⟨v, hv, ?_⟩⟩
      apply pair_ext
      intro h
      rw [← assoc, hv, id_comp, comp_id]
    unfold insertPair
    refine IsIso.comp_isIso' (by infer_instance) (IsIso.comp_isIso' ?_ (by infer_instance))
    exact IsIso.comp_isIso' (by infer_instance) hi
  refine ⟨⟨0, (isZero_single_obj_X (.up ℤ) 0 (A ⊗ B) k hk).eq_of_src _ _, ?_⟩⟩
  apply pair_ext
  intro h
  exact (hk h.symm).elim

lemma target_iso (T : Descent D) : IsIso (targetMap T A B 0 0 0 rfl) := by
  have := pair_iso A B
  unfold targetMap
  dsimp only
  refine IsIso.comp_isIso' ?_ (by infer_instance)
  refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
  apply (isIso_iff_of_reflects_iso _ (CochainComplex.Plus.ι D)).mp
  exact IsIso.comp_isIso' (pair_iso A B) (show IsIso (T.total.inv.app (singlePlus A (ix 0), singlePlus B (ix 0))) by infer_instance)
end


section
variable {X : Scheme.{u}} (R : Type u) [Field R]
local notation "D" => ModSheaf X R
lemma signed_natural {n : ℕ} {A B : D} (f : A ⟶ B) (a : Class R A n) :
    signedClass R a ≫ (singleFunctor D 0).map f =
      signedClass R (A := B) (n := n) (a ≫ (singleFunctor D (ix n)).map f) := by
  unfold signedClass
  rw [Linear.units_smul_comp, assoc, assoc, ← NatTrans.naturality, Functor.comp_map,
    Functor.map_comp, assoc]

variable [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
  [(constantMod X R).Additive]
  (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
  (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i))

lemma globalHom_natural {n : ℕ} {A B : D} (f : A ⟶ B) (a : Class R A n) :
    globalHom R b s a ≫ (Derived.RGamma (ModuleCat.{u} R) X).map ((singleFunctor D 0).map f) =
      globalHom R b s (A := B) (n := n) (a ≫ (singleFunctor D (ix n)).map f) := by
  unfold globalHom
  rw [← b.homEquiv_naturality_right, assoc, signed_natural]

lemma globalNatural : Specs.GeoVolumeTwo.EtaCechCup.globalNatural X R b s := by
  intro n A B f a
  unfold globalClass
  change ((H R n).map ((Derived.RGamma (ModuleCat.{u} R) X).map
    ((singleFunctor D 0).map f))).hom _ = _
  rw [← globalHom_natural]
  unfold evalPlus evaluate
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ← assoc, ← assoc]
  rfl
end

section
open Cup.Classes
open GeoVolumeTwo.EtaCup.Classes
open private GeoVolumeTwo.EtaCup.eval_map from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
variable (X : Scheme.{u}) (R : Type u) [Field R]
local notation "D" => ModSheaf X R
variable [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
  [MonoidalPreadditive (ModSheaf X R)] [HasCoproducts.{0} (ModSheaf X R)]
  (S : Descent (ModuleCat.{u} R)) (T : Descent (ModSheaf X R)) [(constantMod X R).Additive]
  (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
  (e : (Derived.derive (constantMod X R)).prod (Derived.derive (constantMod X R)) ⋙
    T.derived ≅ S.derived ⋙ Derived.derive (constantMod X R))
  (s : ∀ i, gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (generator R i))

lemma transpose_global {A : D} {n : ℕ} (a : Class R A n) :
    transpose R b s (globalHom R b s a) = signedClass R a := by
  unfold transpose globalHom
  rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]

/-- It suffices to compare signed morphisms in the sheaf derived category.
The same adjunction is used in the two input degrees and the output degree. -/
lemma globalProduct_of_signed
    (w : generator R 0 ⟶ (Derived.RGamma (ModuleCat.{u} R) X).obj (gen D 0))
    (laws : Laws R S T b e s w)
    (hs : ∀ (A B : D) (p q : ℕ) (a : Class R A p) (a' : Class R B q)
      (c : Class R (A ⊗ B) (p+q)),
      c ≫ targetMap T A B p q (p+q) rfl = multiply T a a' →
      signedClass R c ≫ targetMap T A B 0 0 0 rfl =
        eqToHom (congrArg (gen D) (Nat.cast_add (R := ℤ) p q)) ≫
          multiply T (signedClass R a) (signedClass R a')) :
    Specs.GeoVolumeTwo.EtaCechCup.globalProduct X R S T b e s := by
  intro A B
  refine ⟨target_iso A B T, ?_⟩
  intro p q a a' c hc
  unfold globalClass
  rw [GeoVolumeTwo.EtaCup.eval_map, recast_eval]
  congr 1
  apply transpose_inj R b s
  erw [transpose_map, transpose_cast, laws.2.1, transpose_global, transpose_global,
    transpose_global]
  exact hs A B p q a a' c hc
  all_goals exact Nat.cast_add p q
end
end GeoVolumeTwo.Etale.CechCup

namespace GeoVolumeTwo.Etale.CechCup
open Category DerivedCategory Pretriangulated
section
variable {D : Type*} [Category* D] [Abelian D] {E : ShortComplex D} (hE : E.ShortExact)

/-- Moving a sequence concentrated in degree i back to degree zero
introduces the sign of the shift on its third arrow. -/
lemma shift_delta (i : ℤ) :
    let t := ((singleFunctors D).shiftIso i 0 i (add_zero i)).hom
    let d := triangleOfSESδ (hE.map_of_exact (single D (.up ℤ) i))
    i.negOnePow • (d⟦i⟧' ≫ (shiftFunctorComm (DerivedCategory D) 1 i).hom.app
      ((singleFunctor D i).obj E.X₁) ≫ (t.app E.X₁)⟦(1 : ℤ)⟧') =
      t.app E.X₃ ≫ hE.singleδ := by
  intro t d
  let T := triangleOfSES (hE.map_of_exact (single D (.up ℤ) i))
  have ht : T ∈ distTriang (DerivedCategory D) := triangleOfSES_distinguished _
  obtain ⟨c, hc, he⟩ := complete_distinguished_triangle_morphism _ _
    (Triangle.shift_distinguished _ ht i) hE.singleTriangle_distinguished
    (t.app E.X₁) (i.negOnePow • t.app E.X₂) (by
      change (i.negOnePow • ((singleFunctor D i).map E.f)⟦i⟧') ≫
        (i.negOnePow • t.app E.X₂) = _
      rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul,
        Int.units_mul_self, one_smul]
      exact t.naturality E.f)
  change ((singleFunctor D i).obj E.X₃)⟦i⟧ ⟶ (singleFunctor D 0).obj E.X₃ at c
  change (i.negOnePow • ((singleFunctor D i).map E.g)⟦i⟧') ≫ c =
    (i.negOnePow • t.app E.X₂) ≫ (singleFunctor D 0).map E.g at hc
  rw [Linear.units_smul_comp, Linear.units_smul_comp] at hc
  have hn := congrArg (fun z => i.negOnePow • z) hc
  simp only [smul_smul, Int.units_mul_self, one_smul] at hn
  have hg : Epi E.g := hE.epi_g
  have eq : c = t.app E.X₃ := by
    apply (cancel_epi (((singleFunctors D).shiftIso i 0 i (add_zero i)).inv.app E.X₃)).mp
    let F := singleFunctor D 0
    have cancel {a b : F.obj E.X₃ ⟶ F.obj E.X₃} (h : F.map E.g ≫ a = F.map E.g ≫ b) : a = b := by
      obtain ⟨u,rfl⟩ := F.map_surjective a
      obtain ⟨v,rfl⟩ := F.map_surjective b
      rw [← F.map_comp, ← F.map_comp] at h
      exact congrArg F.map ((cancel_epi E.g).mp (F.map_injective h))
    apply cancel
    erw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
    exact congrArg (fun z => ((singleFunctors D).shiftIso i 0 i (add_zero i)).inv.app E.X₂ ≫ z) (hn.trans (t.naturality E.g).symm)
  rw [eq] at he
  change (i.negOnePow • (d⟦i⟧' ≫ _)) ≫ _ = _ at he
  rw [Linear.units_smul_comp, assoc] at he
  exact he
end

section
variable {C D : Type*} [Category* C] [Category* D] [HasShift D ℤ]
    (F : SingleFunctors C D ℤ)
lemma slide (i j : ℤ) (h : 1+j=i) (A : C) :
    ((F.shiftIso 1 j i h).hom.app A)⟦i⟧' ≫
      (shiftFunctorAdd' D j 1 i (by omega)).hom.app ((F.functor j).obj A) ≫
      ((F.shiftIso j 0 j (add_zero _)).hom.app A)⟦(1 : ℤ)⟧' =
    (shiftFunctorComm D 1 i).hom.app ((F.functor i).obj A) ≫
      ((F.shiftIso i 0 i (add_zero _)).hom.app A)⟦(1 : ℤ)⟧' := by
  rw [← cancel_mono ((F.shiftIso 1 (-1) 0 (by omega)).hom.app A)]
  simp only [assoc]
  rw [← F.shiftIso_add'_hom_app 1 j i (by omega) (-1) 0 j (by omega) (by omega)]
  rw [← cancel_epi ((shiftFunctorAdd D 1 i).hom.app ((F.functor i).obj A))]
  have hh := F.shiftIso_add'_hom_app i 1 (1+i) rfl (-1) j i (by omega) h A
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd] at hh
  rw [← hh, F.shiftIso_add'_hom_app 1 i (1+i) (by omega) (-1) 0 i (by omega) (by omega)]
  simp [shiftFunctorComm]
end

section
variable {D : Type*} [Category* D] [Abelian D] {E : ShortComplex D}
local notation "F" => DerivedCategory.singleFunctors D
lemma boundary_shift (hE : E.ShortExact) (n : ℕ) {d} (hd : Boundary E n d) :
    let i := ix n
    let j := ix (n+1)
    i.negOnePow • (d⟦i⟧' ≫
      (shiftFunctorAdd' (DerivedCategory D) j 1 i (by unfold j i ix; omega)).hom.app
        (((F).functor j).obj E.X₁) ≫
      (((F).shiftIso j 0 j (add_zero _)).hom.app E.X₁)⟦(1 : ℤ)⟧') =
      -(((F).shiftIso i 0 i (add_zero _)).hom.app E.X₃ ≫ hE.singleδ) := by
  intro i j
  have h : 1+j=i := by unfold j i ix; omega
  have he : d = -(triangleOfSESδ (hE.map_of_exact (single D (.up ℤ) i)) ≫
      ((F).shiftIso 1 j i h).hom.app E.X₁) := by
    rw [boundary_triangle E n hE hd]
    simp [DerivedCategory.singleFunctors, SingleFunctors.postcomp, i, j]
  rw [he, Functor.map_neg, Preadditive.neg_comp, smul_neg, Functor.map_comp, assoc, slide]
  exact congrArg Neg.neg (shift_delta hE i)
end

section
variable {C D : Type*} [Category* C] [Category* D] [HasShift D ℤ]
    (F : SingleFunctors C D ℤ)

@[reassoc] lemma move_source (i j p q : ℤ) (h : j + 1 = i) (hp : 1+p=q) (hi : i+p=0)
    (A : C) {K : D} (a : (F.functor 0).obj A ⟶ K) :
    (F.shiftIso 1 p q hp).hom.app A ≫ (F.shiftIso i p 0 hi).inv.app A ≫
      a⟦i⟧' ≫ (shiftFunctorAdd' D j 1 i h).hom.app K =
      ((F.shiftIso j q 0 (by omega)).inv.app A ≫ a⟦j⟧')⟦(1 : ℤ)⟧' := by
  rw [F.shiftIso_add'_inv_app 1 j i h p q 0 hp (by omega), assoc, assoc, Iso.hom_inv_id_app_assoc,
    NatTrans.naturality, Iso.inv_hom_id_app_assoc, Functor.map_comp]
  rfl
end

section
variable {D : Type*} [Category* D] [Abelian D] {E : ShortComplex D}
local notation "F" => DerivedCategory.singleFunctors D
def rotateClass {U A : D} (n : ℕ)
    (a : (singleFunctor D 0).obj U ⟶ (singleFunctor D (ix n)).obj A) :
    (singleFunctor D n).obj U ⟶ (singleFunctor D 0).obj A :=
  EtaCechTensorShift.sign n • (((F).shiftIso (ix n) n 0 (by unfold ix; omega)).inv.app U ≫
    a⟦ix n⟧' ≫ ((F).shiftIso (ix n) 0 (ix n) (add_zero _)).hom.app A)

lemma rotate_boundary (hE : E.ShortExact) (n : ℕ) {d} (hd : Boundary E n d)
    {U : D} (a : (singleFunctor D 0).obj U ⟶ (singleFunctor D (ix n)).obj E.X₃) :
    (rotateClass (n+1) (U := U) (A := E.X₁) (a ≫ d))⟦(1 : ℤ)⟧' =
      ((F).shiftIso 1 n (↑(n+1 : ℕ)) (by omega)).hom.app U ≫
        rotateClass n a ≫ hE.singleδ := by
  have hb := boundary_shift hE n hd
  dsimp only at hb
  have he : EtaCechTensorShift.sign (n+1) = EtaCechTensorShift.sign n * (-(ix n).negOnePow) := by
    rw [EtaCechTensorShift.sign_succ, ix, Int.negOnePow_neg]
  unfold rotateClass
  rw [Functor.map_units_smul, Functor.map_comp, Functor.map_comp, he,
    mul_smul, Units.neg_smul, Linear.units_smul_comp, Linear.comp_units_smul, assoc, assoc,
    ← neg_neg (((F).shiftIso (ix n) 0 (ix n) (add_zero _)).hom.app E.X₃ ≫ hE.singleδ),
    ← hb, Preadditive.comp_neg, Preadditive.comp_neg, Preadditive.comp_neg, Linear.comp_units_smul,
    Linear.comp_units_smul, Linear.comp_units_smul]
  congr 3
  simp only [Functor.map_comp, assoc]
  erw [(shiftFunctorAdd' (DerivedCategory D) (ix (n+1)) 1 (ix n) (by unfold ix; omega)).hom.naturality_assoc d, move_source_assoc]
  simp only [Functor.map_comp, Functor.comp_map, assoc]
end
end GeoVolumeTwo.Etale.CechCup

namespace GeoVolumeTwo.Etale.CechCup
open Category DerivedCategory.Plus
section
variable {D : Type*} [Category* D] [Abelian D]
lemma lift_single (i j k : ℤ) (h : i+j=k) (A : D) :
    ι.map (((singleFunctors D).shiftIso i j k h).hom.app A) =
      (ι.commShiftIso i).hom.app ((singleFunctor D k).obj A) ≫
      ((DerivedCategory.singleFunctors D).shiftIso i j k h).hom.app A := by
  unfold singleFunctors
  rw [SingleFunctors.map_lift_shiftIso_hom_app]
  simp
  rfl

lemma lift_single_inv (i j k : ℤ) (h : i+j=k) (A : D) :
    ι.map (((singleFunctors D).shiftIso i j k h).inv.app A) =
      ((DerivedCategory.singleFunctors D).shiftIso i j k h).inv.app A ≫
        (ι.commShiftIso i).inv.app ((singleFunctor D k).obj A) := by
  rw [← cancel_epi (ι.map (((singleFunctors D).shiftIso i j k h).hom.app A)),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, lift_single, assoc,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  rfl
end
section
variable {X : Scheme.{u}} (R : Type u) [Field R]
local notation "D" => ModSheaf X R

lemma lift_signed {n : ℕ} {A : D} (a : Class R A n) :
    ι.map (signedClass R a) = rotateClass (U := 𝟙_ D) (A := A) n a.hom := by
  unfold signedClass
  rw [Functor.map_units_smul, Functor.map_comp, Functor.map_comp,
    lift_single, lift_single_inv, assoc]
  erw [Functor.commShiftIso_hom_naturality_assoc, Iso.inv_hom_id_app_assoc]
  rfl

lemma signed_boundary {E : ShortComplex D} (hE : E.ShortExact) (n : ℕ) {d} (hd : Boundary E n d)
    (a : Class R E.X₃ n) :
    (signedClass R (A := E.X₁) (n := n+1) (ObjectProperty.homMk (a.hom ≫ d)))⟦(1 : ℤ)⟧' =
      ((singleFunctors D).shiftIso 1 n (↑(n+1 : ℕ)) (by omega)).hom.app (𝟙_ D) ≫
        signedClass R a ≫ (Derived.triangle hE).mor₃ := by
  apply ι.map_injective
  rw [← cancel_mono ((ι.commShiftIso (1 : ℤ)).hom.app ((singleFunctor D 0).obj E.X₁))]
  erw [Functor.commShiftIso_hom_naturality, Functor.map_comp, Functor.map_comp,
    lift_single, lift_signed, lift_signed]
  have ht : ι.map (Derived.triangle hE).mor₃ ≫
      (ι.commShiftIso (1 : ℤ)).hom.app ((singleFunctor D 0).obj E.X₁) = hE.singleδ := by
    simp only [Derived.triangle, Pretriangulated.Triangle.mk_mor₃,
      CategoryTheory.Functor.map_preimage, assoc, Iso.inv_hom_id_app]
    erw [comp_id]
  simp only [assoc, ht]
  exact congrArg (fun z => (ι.commShiftIso (1 : ℤ)).hom.app (gen D (↑(n+1 : ℕ))) ≫ z)
    (rotate_boundary hE n hd (U := 𝟙_ D) a.hom)
end
end GeoVolumeTwo.Etale.CechCup

namespace GeoVolumeTwo.EtaCechCup
open GeoVolumeTwo.Etale.CechCup

/-- The augmentation comparison, with one normalization for the connecting
homomorphism and the counit cup in every degree. -/
theorem cechCup : Specs.GeoVolumeTwo.EtaCechCup.cechCup.{u} := by
  refine ⟨roofs, ?_⟩
  intro X R _ _ _ _ _ _ S T _ b e s w hn hw laws
  refine ⟨globalNatural R b s, ?_, globalProduct_of_signed X R S T b e s w laws
    (EtaCechTensorShift.signedProduct X R T)⟩
  intro E hE n d hd a
  let c : Class R E.X₁ (n+1) := ObjectProperty.homMk (a.hom ≫ d)
  have hg := EtaCechAdjunctionShift.transfer X R S T b e s w hn hw laws E hE n a c
    (signed_boundary R hE n hd a)
  exact EtaCechEvaluationShift.evaluationShift R
    ((Derived.RGamma (ModuleCat.{u} R) X).mapTriangle.obj (Derived.triangle hE)) n
    (globalHom R b s a) (globalHom R b s c) hg

end GeoVolumeTwo.EtaCechCup
