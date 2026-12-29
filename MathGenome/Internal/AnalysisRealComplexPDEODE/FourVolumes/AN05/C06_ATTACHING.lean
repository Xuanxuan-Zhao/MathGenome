import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_ATTACHING
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.MultiplySlab
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SlabPolynomials
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CompactSections
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Sheaves
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
open TopologicalSpace Set CategoryTheory Opposite Metric Topology
open scoped Ring
namespace FourVolumes.AN05.Attaching
open Slab

variable {n p q : ℕ}
private lemma slabDomain {K : Set ℂ} {T : Set (Cn n)} {c : ℝ} {W : Set (Space n)}
    (hk : IsCompact K) (hc : Convex ℝ K) (ht : IsCompact T) (hw : IsOpen W)
    (hs : (K ∩ {z | z.re = c}) ×ˢ T ⊆ W) :
    ∃ (D : Set ℂ) (Y : Set (Cn n)) (a b : ℝ),
      IsOpen D ∧ Bornology.IsBounded D ∧ Convex ℝ D ∧ IsOpen Y ∧
      K ⊆ D ∧ T ⊆ Y ∧ a < c ∧ c < b ∧
      ∃ (A : Set ℂ) (B : Set (Cn n)), IsCompact A ∧ Convex ℝ A ∧ IsCompact B ∧
        left D b ∩ right D a ⊆ A ∧ Y ⊆ B ∧ A ×ˢ B ⊆ W := by
  obtain ⟨G,H,hg,hh,hgk,hht,gh⟩ := generalized_tube_lemma
    (hk.inter_right (isClosed_eq Complex.continuous_re continuous_const)) ht hw hs
  let Z : Set (ℂ × ℝ) := {x | x.1.re ≠ x.2} ∪ Prod.fst ⁻¹' G
  have hz : IsOpen Z := (isClosed_eq (Complex.continuous_re.comp continuous_fst)
    continuous_snd).isOpen_compl.union (hg.preimage continuous_fst)
  have hz' : K ×ˢ {c} ⊆ Z := by
    rintro ⟨z,t⟩ ⟨h, rfl : t = c⟩
    exact or_iff_not_imp_left.mpr fun he => hgk ⟨h,not_not.mp he⟩
  obtain ⟨M,N,hm,hn,hkm,hcn,mn⟩ := generalized_tube_lemma hk isCompact_singleton hz hz'
  obtain ⟨r,hr,hrm⟩ := hk.exists_cthickening_subset_open hm hkm
  obtain ⟨s,hs',hsh⟩ := ht.exists_cthickening_subset_open hh hht
  obtain ⟨d,hd,hdn⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hn.mem_nhds (hcn rfl))
  let A := cthickening r K ∩ {z | c-d ≤ z.re} ∩ {z | z.re ≤ c+d}
  refine ⟨thickening r K, thickening s T, c-d,c+d,isOpen_thickening,
    hk.isBounded.thickening, hc.thickening _, isOpen_thickening,
    self_subset_thickening hr _, self_subset_thickening hs' _, by linarith, by linarith,
    A,cthickening s T, (hk.cthickening.inter_right
      (isClosed_le continuous_const Complex.continuous_re)).inter_right
        (isClosed_le Complex.continuous_re continuous_const),
    ((hc.cthickening _).inter (convex_halfSpace_ge Complex.reLm.isLinear _)).inter
      (convex_halfSpace_le Complex.reLm.isLinear _), ht.cthickening, ?_,thickening_subset_cthickening _ _,?_⟩
  · exact fun z h => ⟨⟨thickening_subset_cthickening _ _ h.1.1,le_of_lt (show c-d < z.re from h.2.2)⟩,le_of_lt (show z.re < c+d from h.1.2)⟩
  · apply Subset.trans _ gh
    apply Set.prod_mono _ hsh
    rintro z ⟨⟨h,h₁⟩,h₂⟩
    have zN : z.re ∈ N := by
      apply hdn
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      change c-d ≤ z.re at h₁
      change z.re ≤ c+d at h₂
      constructor <;> linarith
    exact (mn (show (z,z.re) ∈ M ×ˢ N from ⟨hrm h,zN⟩)).resolve_left (fun h => h rfl)

abbrev Hol {ι κ : Type} (f : Space n → Matrix ι κ ℂ) (U : Set (Space n)) :=
  ∀ i j, DifferentiableOn ℂ (fun x => f x i j) U

private lemma approx {A : Set ℂ} {B : Set (Cn n)} {W : Set (Space n)}
    (ha : IsCompact A) (hc : Convex ℝ A) (hb : IsCompact B) (hw : IsOpen W)
    (hs : A ×ˢ B ⊆ W) {f : Space n → Mat p q} (hf : Hol f W)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : Space n → Mat p q, Hol g (Set.univ ×ˢ B) ∧
      ∀ x ∈ A ×ˢ B, ∀ i j, ‖f x i j - g x i j‖ < ε := by
  obtain ⟨V,hv,hbv,_,h⟩ := slabPolynomials (ι := Fin p × Fin q)
    (f := fun ij x => f x.swap ij.1 ij.2) hb ha hc (hw.preimage continuous_swap)
    (fun x hx => hs ⟨hx.2,hx.1⟩) (fun ij => (hf ij.1 ij.2).comp
      (differentiable_snd.prodMk differentiable_fst).differentiableOn (fun _ h => h))
  obtain ⟨a,N,c,hc',he'⟩ := h ε he
  refine ⟨fun x => Matrix.of fun i j => ∑ k, c k (i,j) x.2 * (x.1-a)^(k : ℕ),
    fun i j => ?_,fun x hx i j => he' (i,j) x.2 hx.2 x.1 hx.1⟩
  simp only [Matrix.of_apply]
  apply DifferentiableOn.fun_sum
  intro k _
  exact (((holomorphicIff hv).mp (hc' k (i,j))).comp differentiableOn_snd
    (fun _ h => hbv h.2)).mul ((differentiableOn_fst.sub_const a).pow _)

variable {ι κ τ : Type}

private lemma factor [Fintype ι] [DecidableEq ι] {D : Set ℂ} {Y : Set (Cn n)} {a b : ℝ}
    (hd : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D)
    (hy : IsOpen Y) (hab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Space n → Matrix ι ι ℂ,
      Hol E ((left D b ∩ right D a) ×ˢ Y) →
      (∀ x ∈ (left D b ∩ right D a) ×ˢ Y, ∀ i j, ‖E x i j‖ ≤ δ) →
      ∃ B B' C C' : Space n → Matrix ι ι ℂ,
        Hol B (left D b ×ˢ Y) ∧ Hol B' (left D b ×ˢ Y) ∧
        Hol C (right D a ×ˢ Y) ∧ Hol C' (right D a ×ˢ Y) ∧
        (∀ x ∈ left D b ×ˢ Y, B x * B' x = 1) ∧
        (∀ x ∈ right D a ×ˢ Y, C x * C' x = 1) ∧
        ∀ x ∈ (left D b ∩ right D a) ×ˢ Y, (1 + E x) * C x = B x := by
  let e := Fintype.equivFin ι
  obtain ⟨δ,hδ,h⟩ := multiplicativeSplitting D Y a b hd hb hc hy hab (Fintype.card ι)
  refine ⟨δ,hδ,fun E he hε => ?_⟩
  obtain ⟨B,C,hB,hC,hBC⟩ := h (fun x => (E x).submatrix e.symm e.symm)
    (fun i j => ⟨he _ _,fun x hx => hε x hx _ _⟩)
  refine ⟨fun x => (B x).submatrix e e,fun x => (B x)⁻¹ʳ.submatrix e e,
    fun x => (C x)⁻¹ʳ.submatrix e e, fun x => (C x).submatrix e e,
    fun i j => (hB.2 _ _).1,fun i j => (hB.2 _ _).2,
    fun i j => (hC.2 _ _).2,fun i j => (hC.2 _ _).1,?_,?_,?_⟩
  · intro x hx
    rw [Matrix.submatrix_mul_equiv,Ring.mul_inverse_cancel _ (hB.1 x hx),Matrix.submatrix_one_equiv]
  · intro x hx
    rw [Matrix.submatrix_mul_equiv,Ring.inverse_mul_cancel _ (hC.1 x hx),Matrix.submatrix_one_equiv]
  · intro x hx
    have h1 := congrArg (fun M => Matrix.submatrix M e e) (hBC x hx)
    have h2 : 1 + E x = (B x * C x).submatrix e e := by
      simpa [Matrix.submatrix_add,Matrix.submatrix_submatrix] using h1
    rw [h2,Matrix.submatrix_mul_equiv,mul_assoc,
      Ring.mul_inverse_cancel _ (hC.1 x ⟨hx.1.2,hx.2⟩),mul_one]

def errorBlock {R : Type} [Ring R] [Fintype κ]
    (f : Matrix ι κ R) (g : Matrix κ ι R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks (f * g) f g 0

private lemma smallError {S : Set (Space n)} {f : Space n → Mat p q} {g : Space n → Mat q p}
    {δ ε : ℝ} (he : ε ≤ δ) (he' : (q : ℝ) * ε ≤ 1)
    (hf : Hol f S) (hg : Hol g S)
    (bf : ∀ x ∈ S, ∀ i j, ‖f x i j‖ ≤ ε) (bg : ∀ x ∈ S, ∀ i j, ‖g x i j‖ ≤ ε)
    (hd : 0 < δ) :
    Hol (fun x => errorBlock (f x) (g x)) S ∧
    ∀ x ∈ S, ∀ i j, ‖errorBlock (f x) (g x) i j‖ ≤ δ := by
  constructor
  · rintro (i|i) (j|j)
    · simp only [errorBlock, Matrix.fromBlocks_apply₁₁, Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun k _ => (hf i k).mul (hg k j)
    · exact hf i j
    · exact hg i j
    · exact differentiableOn_const _
  · rintro x hx (i|i) (j|j)
    · change ‖(f x * g x) i j‖ ≤ δ
      rw [Matrix.mul_apply]
      calc
        _ ≤ ∑ _k : Fin q, ε * δ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul (bf x hx i k) ((bg x hx k j).trans he) (norm_nonneg _)
            ((norm_nonneg _).trans (bf x hx i k)))
        _ = (q : ℝ) * ε * δ := by simp [mul_assoc]
        _ ≤ δ := mul_le_of_le_one_left hd.le he'
    · exact (bf x hx i j).trans he
    · exact (bg x hx i j).trans he
    · simpa [errorBlock] using hd.le

section Algebra
variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
  [Fintype ι] [Fintype κ]

def act (s : ι → M) (A : Matrix ι κ R) : κ → M := fun j => ∑ i, A i j • s i

lemma act_mul (comm : ∀ a b : R, a*b = b*a) (s : ι → M)
    (A : Matrix ι κ R) (B : Matrix κ τ R) :
    act (act s A) B = act s (A * B) := by
  funext j
  simp only [act,Finset.smul_sum,smul_smul,Matrix.mul_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [comm]

lemma act_one [DecidableEq ι] (s : ι → M) : act s (1 : Matrix ι ι R) = s := by
  funext j
  simp [act,Matrix.one_apply,ite_smul]

omit [Fintype κ] in
lemma act_sub (s : ι → M) (A B : Matrix ι κ R) :
    act s (A-B) = act s A - act s B := by
  funext j
  simp [act,sub_smul,Finset.sum_sub_distrib]

lemma act_blocks (s : ι → M) (t : κ → M) (A : Matrix ι ι R) (B : Matrix ι κ R)
    (C : Matrix κ ι R) (D : Matrix κ κ R) :
    act (Sum.elim s t) (Matrix.fromBlocks A B C D) =
      Sum.elim (act s A + act t C) (act s B + act t D) := by
  funext j
  cases j <;> simp [act,Fintype.sum_sum_type]

lemma transition [DecidableEq ι] [DecidableEq κ] (comm : ∀ a b : R, a*b = b*a)
    (s : ι → M) (t : κ → M) (V V' : Matrix ι κ R) (U U' : Matrix κ ι R)
    (h : act s V = t) (k : act t U = s) :
    act (Sum.elim s (act s V')) (1 + errorBlock (V-V') (U'-U)) =
      Sum.elim (act t U') t := by
  have aux : (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) R) + errorBlock (V-V') (U'-U) =
      Matrix.fromBlocks 1 (V-V') 0 1 * Matrix.fromBlocks 1 0 (U'-U) 1 := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, errorBlock, Matrix.fromBlocks_add]
    simp
  have z (r : ι → M) : act r (0 : Matrix ι κ R) = 0 := by ext; simp [act]
  have w (r : κ → M) : act r (0 : Matrix κ ι R) = 0 := by ext; simp [act]
  rw [aux,← act_mul comm,act_blocks,act_one,act_one,w,add_zero,act_sub,h,
    sub_add_cancel,act_blocks,act_one,act_one,z,zero_add,act_sub,k,add_sub_cancel]

end Algebra

variable {X : TopCat.{0}} {P : TopCat.LocalPredicate (fun _ : X => ℂ)}
  {O : FunctionRingSheaf P} {F : Modules O.ring}
  {U V W : Opens X}

abbrev Row (F : Modules O.ring) (U : Opens X) (ι : Type) := ι → Sections F U
abbrev Coeff (O : FunctionRingSheaf P) (U : Opens X) (ι κ : Type) :=
  Matrix ι κ (Scalars O.ring U)

def res (F : Modules O.ring) (h : V ≤ U) (s : Row F U ι) : Row F V ι :=
  fun i => restrict F h (s i)

def cut (O : FunctionRingSheaf P) (h : V ≤ U) (A : Coeff O U ι κ) : Coeff O V ι κ :=
  A.map (O.ring.obj.map (homOfLE h).op)

lemma comm (O : FunctionRingSheaf P) (U : Opens X) (a b : Scalars O.ring U) :
    a*b = b*a := O.inj U (by rw [map_mul,map_mul,mul_comm])

lemma res_act [Fintype ι] (h : V ≤ U) (s : Row F U ι) (A : Coeff O U ι κ) :
    res F h (act s A) = act (res F h s) (cut O h A) := by
  funext j
  change F.val.restrictₛₗ (homOfLE h).op (∑ i, A i j • s i) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => F.val.map_smul (homOfLE h).op (A i j) (s i)

lemma res_res (h : V ≤ U) (k : W ≤ V) (s : Row F U ι) :
    res F k (res F h s) = res F (k.trans h) s :=
  funext fun i => (F.val.map_comp_apply (homOfLE h).op (homOfLE k).op (s i)).symm

lemma res_pair (h : V ≤ U) (s : Row F U ι) (t : Row F U κ) :
    res F h (Sum.elim s t) = Sum.elim (res F h s) (res F h t) := by
  funext i
  cases i <;> rfl

lemma glue (s : Sections F U) (t : Sections F V)
    (h : restrict F (inf_le_left : U ⊓ V ≤ U) s = restrict F inf_le_right t) :
    ∃ r : Sections F (U ⊔ V), restrict F le_sup_left r = s ∧ restrict F le_sup_right r = t := by
  let D : Bool → Opens X := fun i => cond i U V
  let m : ∀ i, D i ≤ U ⊔ V := by rintro (_|_); exact le_sup_right; exact le_sup_left
  let f : ∀ i, Sections F (D i) := by rintro (_|_); exact t; exact s
  have cover : U ⊔ V ≤ iSup D := sup_le (le_iSup D true) (le_iSup D false)
  obtain ⟨r,hr,_⟩ := (underlying F).existsUnique_gluing' D _ (fun i => homOfLE (m i))
    cover f (by
      rintro (_|_) (_|_)
      · rfl
      · change restrict F (inf_le_left : V ⊓ U ≤ V) t = restrict F inf_le_right s
        generalize_proofs a b
        revert a b
        rw [inf_comm]
        exact fun _ _ => h.symm
      · exact h
      · rfl)
  exact ⟨r,hr true,hr false⟩

lemma transfer [Fintype ι] {K : Set X} {s : Row F U (Fin p)}
    (hs : GeneratesOn F s K) (h : V ≤ U) (hv : K ⊆ V) (k : V ≤ W)
    (r : Row F W ι) (A : Coeff O V ι ι) (j : Fin p → ι)
    (he : ∀ i, act (res F k r) A (j i) = res F h s i) :
    GeneratesOn F (r ∘ (Fintype.equivFin ι).symm) K := by
  refine ⟨hv.trans k,?_⟩
  intro D d t x hx xd
  obtain ⟨Z,z,xz,a,ea⟩ := hs.2 (D ⊓ V) (inf_le_right.trans h)
    (restrict F inf_le_left t) x hx ⟨xd,hv hx⟩
  let l : Z ≤ V := z.trans inf_le_right
  let m : Z ≤ D := z.trans inf_le_left
  refine ⟨Z,m,xz,?_⟩
  have eq : act (res F (l.trans k) r) (cut O l A) = res F l (act (res F k r) A) := by
    rw [res_act,res_res]
  rw [familyMap,Fintype.linearCombination_apply] at ea
  simp only [familyMap,Fintype.linearCombination_apply]
  rw [← Submodule.mem_span_range_iff_exists_fun]
  have et : restrict F m t = restrict F z (restrict F (inf_le_left : D ⊓ V ≤ D) t) :=
    F.val.map_comp_apply (homOfLE inf_le_left).op (homOfLE z).op t
  rw [et,← ea]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have ei : restrict F (l.trans h) (s i) = act (res F (l.trans k) r) (cut O l A) (j i) := by
    rw [eq]
    exact ((congrFun (res_res h l s) i).symm.trans
      (congrArg (restrict F l) (he i).symm))
  rw [ei]
  refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨Fintype.equivFin ι b, by simp [res]⟩

lemma liftFace {K : Set X} {s : Row F U (Fin p)} (h : SurjectsOn F s K)
    (hv : K ⊆ V) (t : Row F V (Fin q)) :
    ∃ (W : Opens X) (u : W ≤ U) (v : W ≤ V), K ⊆ W ∧
      ∃ A : Coeff O W (Fin p) (Fin q), act (res F u s) A = res F v t := by
  obtain ⟨W,u,v,k,hh⟩ := h V hv q t
  choose a ha using hh
  exact ⟨W,u,v,k,Matrix.of fun i j => a j i,funext ha⟩

variable {e : X → Space n}

def Chart (_O : FunctionRingSheaf P) (e : X → Space n) :=
  ∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
    ∃ g : Space n → ℂ, DifferentiableOn ℂ g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x

def value (O : FunctionRingSheaf P) (x : U) : Scalars O.ring U →+* ℂ :=
  (Pi.evalRingHom _ x).comp (O.eval U)

def Represents (O : FunctionRingSheaf P) (e : X → Space n)
    (A : Coeff O U ι κ) (f : Space n → Matrix ι κ ℂ) :=
  ∀ x : U, (A.map (value O x)) = f (e x.val)

lemma toFun (hc : Chart O e) (A : Coeff O U ι κ) :
    ∃ f, Hol f (e '' (U : Set X)) ∧ Represents O e A f := by
  choose g hg he using fun i j => (hc U _).mp
    ((O.image U (O.eval U (A i j))).mp ⟨A i j,rfl⟩)
  exact ⟨fun x => Matrix.of fun i j => g i j x,hg,
    fun x => Matrix.ext fun i j => (he i j x).symm⟩

lemma ofFun (hc : Chart O e) {f : Space n → Matrix ι κ ℂ} {S : Set (Space n)}
    (hf : Hol f S) (hs : MapsTo e U S) :
    ∃ A : Coeff O U ι κ, Represents O e A f := by
  choose a ha using fun i j => (O.image U (fun x => f (e x.val) i j)).mpr
    ((hc U _).mpr ⟨_,(hf i j).mono (mapsTo_iff_image_subset.mp hs),fun _ => rfl⟩)
  exact ⟨Matrix.of a,fun x => Matrix.ext fun i j => congrFun (ha i j) x⟩

lemma Represents.cutTo {A : Coeff O U ι κ} {f : Space n → Matrix ι κ ℂ}
    (h : Represents O e A f) (k : V ≤ U) : Represents O e (cut O k A) f := by
  intro x
  rw [← h ⟨x.val,k x.property⟩]
  exact Matrix.ext fun i j => O.res (homOfLE k) (A i j) x

lemma coeff_ext {A B : Coeff O U ι κ}
    (h : ∀ x : U, A.map (value O x) = B.map (value O x)) : A = B :=
  Matrix.ext fun i j => O.inj U (funext fun x => congrArg (fun M => M i j) (h x))


lemma inverseCoeff [Fintype ι] [DecidableEq ι] (hc : Chart O e)
    {f g : Space n → Matrix ι ι ℂ} {S : Set (Space n)}
    (hf : Hol f S) (hg : Hol g S) (hs : MapsTo e U S) (he : ∀ x ∈ S, f x * g x = 1) :
    ∃ A A' : Coeff O U ι ι, Represents O e A f ∧ A * A' = 1 := by
  obtain ⟨A,a⟩ := ofFun hc hf hs
  obtain ⟨B,b⟩ := ofFun hc hg hs
  refine ⟨A,B,a,coeff_ext fun x => ?_⟩
  rw [Matrix.map_mul,a x,b x,he _ (hs x.property),Matrix.map_one _ (map_zero _) (map_one _)]

lemma errorEq [Fintype κ] [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {A A' : Coeff O W ι κ} {D D' : Coeff O W κ ι}
    {B C : Coeff O W (ι ⊕ κ) (ι ⊕ κ)} {f f' g g' b c}
    (ha : Represents O e A f) (ha' : Represents O e A' f')
    (hd : Represents O e D g) (hd' : Represents O e D' g')
    (hb : Represents O e B b) (hc : Represents O e C c)
    (he : ∀ x : W, (1 + errorBlock (f (e x.val) - f' (e x.val))
      (g' (e x.val) - g (e x.val))) * c (e x.val) = b (e x.val)) :
    (1 + errorBlock (A-A') (D'-D)) * C = B := by
  apply coeff_ext
  intro x
  rw [Matrix.map_mul, Matrix.map_add _ (map_add _),Matrix.map_one _ (map_zero _) (map_one _),
    errorBlock,Matrix.fromBlocks_map,Matrix.map_mul,Matrix.map_sub _ (map_sub _),
    Matrix.map_sub _ (map_sub _),Matrix.map_zero _ (map_zero _),
    ha x,ha' x,hd x,hd' x,hb x,hc x]
  exact he x

abbrev Both (p q : ℕ) := Fin p ⊕ Fin q

lemma attachRows {L H : Set X} {s : Row F U (Fin p)} {t : Row F V (Fin q)}
    (hs : GeneratesOn F s L) (ht : GeneratesOn F t H)
    {I J : Opens X} (i : I ≤ U) (j : J ≤ V) (li : L ⊆ I) (hj : H ⊆ J)
    (A : Coeff O (I ⊓ J) (Fin p) (Fin q)) (D : Coeff O (I ⊓ J) (Fin q) (Fin p))
    (a : act (res F (inf_le_left.trans i) s) A = res F (inf_le_right.trans j) t)
    (d : act (res F (inf_le_right.trans j) t) D = res F (inf_le_left.trans i) s)
    (A' : Coeff O I (Fin p) (Fin q)) (D' : Coeff O J (Fin q) (Fin p))
    (B B' : Coeff O I (Both p q) (Both p q)) (C C' : Coeff O J (Both p q) (Both p q))
    (bb : B * B' = 1) (cc : C * C' = 1)
    (eq : (1 + errorBlock (A - cut O inf_le_left A') (cut O inf_le_right D' - D)) *
      cut O inf_le_right C = cut O inf_le_left B) :
    ∃ (W : Opens X) (r : ℕ) (u : Fin r → Sections F W), GeneratesOn F u (L ∪ H) := by
  let l := Sum.elim (res F i s) (act (res F i s) A')
  let r := Sum.elim (act (res F j t) D') (res F j t)
  have agree : res F (inf_le_left : I ⊓ J ≤ I) (act l B) = res F inf_le_right (act r C) := by
    unfold l r
    simp only [res_act,res_pair,res_res]
    rw [← eq,← act_mul (comm O _),transition (comm O _) _ _ _ _ _ _ a d]
  choose u hu ku using fun b => glue (F := F) (act l B b) (act r C b) (congrFun agree b)
  have leftRow : act (res F le_sup_left u) B' = l := by
    rw [show res F le_sup_left u = act l B from funext hu,act_mul (comm O _),bb,act_one]
  have rightRow : act (res F le_sup_right u) C' = r := by
    rw [show res F le_sup_right u = act r C from funext ku,act_mul (comm O _),cc,act_one]
  have genL := transfer hs i li le_sup_left u B' Sum.inl (fun b => congrFun leftRow (.inl b))
  have genH := transfer ht j hj le_sup_right u C' Sum.inr (fun b => congrFun rightRow (.inr b))
  refine ⟨I ⊔ J,_,u ∘ (Fintype.equivFin _).symm,union_subset genL.1 genH.1,?_⟩
  rintro Y h v x (hx|hx)
  · exact genL.2 Y h v x hx
  · exact genH.2 Y h v x hx

lemma shrinkAct {s : Row F U (Fin p)} {t : Row F V (Fin q)}
    {A : Coeff O W (Fin p) (Fin q)} {u : W ≤ U} {v : W ≤ V}
    (h : act (res F u s) A = res F v t) {Z : Opens X} (k : Z ≤ W) :
    act (res F (k.trans u) s) (cut O k A) = res F (k.trans v) t := by
  simpa only [res_act,res_res] using congrArg (res F k) h

/- Stabilize the two rows by adjoining approximations to the opposite row.
The exact change is a product of two small shears. -/
set_option maxHeartbeats 1200000 in
theorem attaching : statement := by
  intro n X e he P O ho F _ K T c hk hc ht L H el eh U V p q s t hs ht' surS surT
  have chart : Chart O e := ho
  obtain ⟨W₁,u₁,v₁,k₁,A₁,h₁⟩ := liftFace surS (inter_subset_right.trans ht'.1) t
  obtain ⟨W₂,v₂,u₂,k₂,D₂,h₂⟩ := liftFace surT (inter_subset_left.trans hs.1) s
  let W := W₁ ⊓ W₂
  have kw : L ∩ H ⊆ W := fun _ h => ⟨k₁ h,k₂ h⟩
  have hw := he.isOpenMap _ W.isOpen
  have face : (K ∩ {z | z.re = c}) ×ˢ T ⊆ e '' (W : Set X) := by
    apply Subset.trans _ (image_mono kw)
    rw [image_inter he.injective,el,eh]
    rintro ⟨z,y⟩ ⟨⟨hz,hc'⟩,hy⟩
    change z.re = c at hc'
    exact ⟨⟨⟨hz,hc'.le⟩,hy⟩,⟨⟨hz,hc'.ge⟩,hy⟩⟩
  obtain ⟨D,Y,a,b,hd,hbd,cd,hy,kd,ty,ac,cb,M,N,hm,cm,hn,dm,yn,mw⟩ :=
    slabDomain hk hc ht hw face
  let S := (left D b ∩ right D a) ×ˢ Y
  have sm : S ⊆ M ×ˢ N := Set.prod_mono dm yn
  have sn : S ⊆ (univ : Set ℂ) ×ˢ N := Set.prod_mono (subset_univ _) yn
  have sw := sm.trans mw
  have hL : IsOpen (left D b ×ˢ Y) :=
    (hd.inter (isOpen_lt Complex.continuous_re continuous_const)).prod hy
  have hH : IsOpen (right D a ×ˢ Y) :=
    (hd.inter (isOpen_lt continuous_const Complex.continuous_re)).prod hy
  let I : Opens X := U ⊓ ⟨_,hL.preimage he.continuous⟩
  let J : Opens X := V ⊓ ⟨_,hH.preimage he.continuous⟩
  have li : L ⊆ I := by
    intro x hx
    have hx' := el ▸ (mem_image_of_mem e hx : e x ∈ e '' L)
    exact ⟨hs.1 hx,⟨kd hx'.1.1,lt_of_le_of_lt hx'.1.2 cb⟩,ty hx'.2⟩
  have hj : H ⊆ J := by
    intro x hx
    have hx' := eh ▸ (mem_image_of_mem e hx : e x ∈ e '' H)
    exact ⟨ht'.1 hx,⟨kd hx'.1.1,lt_of_lt_of_le ac hx'.1.2⟩,ty hx'.2⟩
  have iL : MapsTo e I (left D b ×ˢ Y) := fun _ h => h.2
  have jH : MapsTo e J (right D a ×ˢ Y) := fun _ h => h.2
  have ij : MapsTo e (↑(I ⊓ J) : Set X) S := fun _ h =>
    ⟨⟨(iL h.1).1,(jH h.2).1⟩,(iL h.1).2⟩
  have ijw : I ⊓ J ≤ W := fun x hx => he.injective.mem_set_image.mp (sw (ij hx))
  have a1 := shrinkAct h₁ (inf_le_left : W ≤ W₁)
  have d2 := shrinkAct h₂ (inf_le_right : W ≤ W₂)
  obtain ⟨f,hf,af⟩ := toFun chart (cut O (inf_le_left : W ≤ W₁) A₁)
  obtain ⟨g,hg,dg⟩ := toFun chart (cut O (inf_le_right : W ≤ W₂) D₂)
  obtain ⟨δ,hδ,split⟩ := factor (ι := Both p q) hd hbd cd hy (ac.trans cb)
  let ε := min δ (1/((q : ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  have qe : (q : ℝ) * ε ≤ 1 := by
    calc
      _ ≤ ((q : ℝ)+1) * ε := by gcongr; linarith
      _ ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨f',hf',bf⟩ := approx hm cm hn hw mw hf hε
  obtain ⟨g',hg',bg⟩ := approx hm cm hn hw mw hg hε
  obtain ⟨hol,bound⟩ := smallError (S := S) (f := fun x => f x - f' x)
    (g := fun x => g' x - g x) (min_le_left _ _) qe
    (fun i j => ((hf i j).mono sw).sub ((hf' i j).mono sn))
    (fun i j => ((hg' i j).mono sn).sub ((hg i j).mono sw))
    (fun x hx i j => (bf x (sm hx) i j).le)
    (fun x hx i j => by rw [Matrix.sub_apply,norm_sub_rev]; exact (bg x (sm hx) i j).le) hδ
  obtain ⟨B,B',C,C',hb,hb',hc₁,hc₂,bb,cc,eq⟩ := split _ hol bound
  obtain ⟨b₁,b₂,eb,ib⟩ := inverseCoeff chart hb hb' iL bb
  obtain ⟨c₁,c₂,ec,ic⟩ := inverseCoeff chart hc₁ hc₂ jH cc
  obtain ⟨A',af'⟩ := ofFun chart hf' (U := I) (fun _ h => ⟨trivial,yn (iL h).2⟩)
  obtain ⟨D',dg'⟩ := ofFun chart hg' (U := J) (fun _ h => ⟨trivial,yn (jH h).2⟩)
  exact attachRows hs ht' (show I ≤ U from inf_le_left) (show J ≤ V from inf_le_left)
    li hj _ _ (shrinkAct a1 ijw) (shrinkAct d2 ijw) A' D' b₁ b₂ c₁ c₂ ib ic
    (errorEq (af.cutTo ijw) (af'.cutTo inf_le_left) (dg.cutTo ijw) (dg'.cutTo inf_le_right)
      (eb.cutTo inf_le_left) (ec.cutTo inf_le_right) (fun x => eq _ (ij x.property)))

/-- Passing from single germ lifts to the finite families in SurjectsOn. -/
lemma surjectsOn_of_single {K : Set X} {s : Row F U (Fin p)}
    (h : ∀ (V : Opens X), K ⊆ V → ∀ t : Sections F V,
      ∃ (W : Opens X) (u : W ≤ U) (v : W ≤ V), K ⊆ W ∧
        ∃ a, familyMap F s u a = restrict F v t) (ku : K ⊆ U) :
    SurjectsOn F s K := by
  intro V kv q t
  choose W u v k a ha using fun i => h V kv (t i)
  let Z : Opens X := ⟨(U : Set X) ∩ V ∩ ⋂ i, (W i : Set X),
    (U.isOpen.inter V.isOpen).inter (isOpen_iInter_of_finite fun i => (W i).isOpen)⟩
  refine ⟨Z,fun _ hz => hz.1.1,fun _ hz => hz.1.2,
    fun _ hx => ⟨⟨ku hx,kv hx⟩,mem_iInter.mpr fun i => k i hx⟩,fun i => ?_⟩
  have l : Z ≤ W i := fun _ hz => mem_iInter.mp hz.2 i
  refine ⟨restrictTuple O.ring l (a i),?_⟩
  rw [← familyMap_restrict F s (u i) l,ha i]
  exact (F.val.map_comp_apply (homOfLE (v i)).op (homOfLE l).op (t i)).symm

/-- Any complex linear change to the cut coordinates preserves the analytic
scalar convention, including permutations and rotations of the cut axis. -/
lemma chart_of_coordinates {m : ℕ} (d : X → Cn m) (hd : IsOpenEmbedding d)
    (l : Cn m ≃L[ℂ] Space n)
    (h : ∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Cn m → ℂ, HolomorphicOn g (d '' (U : Set X)) ∧ ∀ x : U, g (d x.val) = f x) :
    Chart O (l ∘ d) := by
  intro U f
  rw [h]
  have hu := hd.isOpenMap _ U.isOpen
  constructor
  · rintro ⟨g,hg,hf⟩
    refine ⟨g ∘ l.symm, ((holomorphicIff hu).mp hg).comp l.symm.differentiable.differentiableOn
      ?_,fun x => by simp [hf x]⟩
    rintro _ ⟨x,hx,rfl⟩
    simpa using (mem_image_of_mem d hx : d x ∈ d '' (U : Set X))
  · rintro ⟨g,hg,hf⟩
    refine ⟨g ∘ l, (holomorphicIff hu).mpr
      (hg.comp l.differentiable.differentiableOn ?_),hf⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,rfl⟩

end FourVolumes.AN05.Attaching
