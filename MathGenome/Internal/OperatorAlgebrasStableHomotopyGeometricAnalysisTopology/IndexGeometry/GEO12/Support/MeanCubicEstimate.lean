import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanCubicEstimate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanJetRegularity

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.MeanFlow
open IndexGeometry.GEO12.MeanBounds IndexGeometry.GEO12.MeanJetRegularity Set Filter
namespace IndexGeometry.GEO12.MeanCubicEstimate
variable {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m}
  {g : ℝ → RiemannianMetric M} {y : ℕ → ℝ → M → ℝ}

def Represents (F : ℝ → M → Ambient m) (T : ℝ) (g : ℝ → RiemannianMetric M)
    (y : ℕ → ℝ → M → ℝ) :=
  ∀ t ∈ Ico 0 T, ∀ x, (∃ N, LocalNormal F (Ico 0 T) t x N) ∧
    ∀ N, LocalNormal F (Ico 0 T) t x N → ∀ k, y k t x = energy (g t) (F t) (N t) k x

lemma timeDerivative (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M) :
    HasDerivAt (fun r => y k r x) (deriv (fun r => y k r x) t) t := by
  have hi : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
  have hs : ContMDiffWithinAt 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun r : ℝ => (r,x)) (Ico 0 T) t :=
    contMDiffWithinAt_id.prodMk contMDiffWithinAt_const
  have hc := (energyReg hf.2 hi hg y hy k x).comp (f := fun r => (r,x)) t hs
    (fun _ h => ⟨h,trivial⟩)
  exact ((contMDiffWithinAt_iff_contDiffWithinAt.mp hc).contDiffAt
    (Ico_mem_nhds ht.1 ht.2) |>.differentiableAt (by simp)).hasDerivAt

abbrev Components (m k : ℕ) := Fin (2+k) → Fin (m+1)
abbrev Arrays (m : ℕ) := ∀ k : ℕ, Arr m (2+k)

def entry (A : Arrays m) (k : ℕ) (v : Components m k) := A k (orth m ∘ v)

lemma entry_bound (A : Arrays m) (k : ℕ) (v : Components m k) :
    |entry A k v| ≤ Real.sqrt (square (A k)) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs, pow_two]
  exact Finset.single_le_sum (f := fun w : Components m k => entry A k w * entry A k w)
    (fun w _ => mul_self_nonneg _) (Finset.mem_univ v)

lemma arraysAt (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) {t : ℝ} (ht : t ∈ Ico 0 T) {x : M}
    {N : ℝ → M → Ambient m} (hn : LocalNormal F (Ico 0 T) t x N) :
    ∃ A : Arrays m, ∀ k, Tangential (N t x) (A k) ∧
      (∀ V, jet (g t) (F t) (N t) k x V = A k (differential (F t) x ∘ V)) ∧
      y k t x = square (A k) := by
  choose B _hB hrep using jetRep hf.2 ht hg hn
  refine ⟨fun k => B k t x, fun k => ?_⟩
  obtain ⟨ha,he⟩ := (hrep k).self_of_nhdsWithin ⟨ht,trivial⟩
  refine ⟨ha,he,?_⟩
  rw [(hy t ht x).2 N hn,energy,funext he]
  exact pairRep (hf.2.2.2.2 t ht).1 (hg t ht x) (hn.2.self_of_nhdsWithin ⟨ht,trivial⟩)
    _ _ _ ha ha

lemma largestProduct (r : ℕ → ℝ) (k : ℕ) :
    ∃ a b c : ℕ, a+b+c = k ∧ ∀ i j l : ℕ, i+j+l = k →
      r i * r j * r l ≤ r a * r b * r c := by
  let S := ((Finset.range (k+1)) ×ˢ (Finset.range (k+1))).filter fun p => p.1+p.2 ≤ k
  have hs : S.Nonempty := ⟨(0,0), by simp [S]⟩
  obtain ⟨⟨a,b⟩,hab,hmax⟩ := Finset.exists_max_image S
    (fun p => r p.1 * r p.2 * r (k-(p.1+p.2))) hs
  have h : a+b ≤ k := (Finset.mem_filter.mp hab).2
  refine ⟨a,b,k-(a+b),Nat.add_sub_of_le h,fun i j l he => ?_⟩
  have hm := hmax (i,j) (by simp [S]; omega)
  simpa only [show k-(i+j) = l by omega] using hm

section Algebra
variable {X : Type} {k : ℕ}
abbrev Fields (m : ℕ) (X : Type) := ∀ k, Components m k → X → ℝ

/-- A sum with constant coefficients, uniform over all frame points. -/
inductive Triple (J : Fields m X) (k : ℕ) : (X → ℝ) → Prop
  | term {a b c : ℕ} (h : a+b+c = k) (u : Components m a) (v : Components m b)
      (w : Components m c) : Triple J k (J a u * J b v * J c w)
  | add {f g} : Triple J k f → Triple J k g → Triple J k (f+g)
  | scale (r : ℝ) {f} : Triple J k f → Triple J k (r • f)
  | zero : Triple J k 0

variable {J : Fields m X} {f g' : X → ℝ}

lemma Triple.sub (hf : Triple J k f) (hg : Triple J k g') : Triple J k (f-g') := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma Triple.sum {ι : Type} [Fintype ι] {u : ι → X → ℝ} (h : ∀ i, Triple J k (u i)) :
    Triple J k (∑ i, u i) := by
  classical
  suffices ∀ s : Finset ι, Triple J k (∑ i ∈ s, u i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Triple.zero : Triple J k 0)
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma Triple.bound (hf : Triple J k f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : X) (r : ℕ → ℝ) (B : ℝ),
      (∀ a v, |J a v p| ≤ r a) → 0 ≤ B →
      (∀ a b c, a+b+c = k → r a * r b * r c ≤ B) → |f p| ≤ C * B := by
  induction hf with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | term h u v w =>
    refine ⟨1,zero_le_one,fun p r B hr _ hb => ?_⟩
    simp only [Pi.mul_apply,abs_mul,one_mul]
    exact le_trans (mul_le_mul (mul_le_mul (hr _ u) (hr _ v) (abs_nonneg _)
      ((abs_nonneg _).trans (hr _ u))) (hr _ w) (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans (hr _ u)) ((abs_nonneg _).trans (hr _ v)))) (hb _ _ _ h)
  | add _ _ ih il =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨D,hD,l⟩ := il
    refine ⟨C+D,add_nonneg hC hD,fun p r B hr hp hb => ?_⟩
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h p r B hr hp hb) (l p r B hr hp hb))
  | scale s _ ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨|s| * C,mul_nonneg (abs_nonneg _) hC,fun p r B hr hp hb => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h p r B hr hp hb) (abs_nonneg _)

/-- Relational differentiation avoids requiring a linear operator on nonsmooth functions. -/
structure Direction (X : Type) where
  D : (X → ℝ) → (X → ℝ) → Prop
  unique : ∀ {a b c}, D a b → D a c → b = c
  zero : D 0 0
  add : ∀ {a b u v}, D a u → D b v → D (a+b) (u+v)
  sub : ∀ {a b u v}, D a u → D b v → D (a-b) (u-v)
  scale : ∀ (s : ℝ) {a u}, D a u → D (s • a) (s • u)
  mul : ∀ {a b u v}, D a u → D b v → D (a*b) (u*b+a*v)

abbrev prepend {m k : ℕ} (i : Fin (m+1)) (v : Components m k) : Components m (k+1) :=
  Fin.cons i v

def Shifts (d : Direction X) (J : Fields m X) (i : Fin (m+1)) :=
  ∀ k v, d.D (J k v) (J (k+1) (prepend i v))

lemma Triple.diff (hf : Triple J k f) {d : Direction X} {i : Fin (m+1)}
    (hd : Shifts d J i) : ∃ u, d.D f u ∧ Triple J (k+1) u := by
  induction hf with
  | zero => exact ⟨_,d.zero,.zero⟩
  | term h u v w =>
    refine ⟨_,d.mul (d.mul (hd _ u) (hd _ v)) (hd _ w),?_⟩
    rw [add_mul]
    exact .add (.add (.term (by omega) _ _ _) (.term (by omega) _ _ _)) (.term (by omega) _ _ _)
  | add _ _ ih il =>
    obtain ⟨_,hu,ha⟩ := ih
    obtain ⟨_,hv,hb⟩ := il
    exact ⟨_,d.add hu hv,ha.add hb⟩
  | scale s _ ih =>
    obtain ⟨_,hu,ha⟩ := ih
    exact ⟨_,d.scale s hu,ha.scale s⟩

lemma Direction.sum (d : Direction X) {ι : Type} [Fintype ι] {a b : ι → X → ℝ}
    (h : ∀ i, d.D (a i) (b i)) : d.D (∑ i, a i) (∑ i, b i) := by
  classical
  suffices ∀ s : Finset ι, d.D (∑ i ∈ s, a i) (∑ i ∈ s, b i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using d.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact d.add (h i) ih

def traceJet (J : Fields m X) (k : ℕ) (v : Components m k) :=
  ∑ j : Fin (m+1), J (k+2) (prepend j (prepend j v))

def swap (J : Fields m X) (k : ℕ) (i j : Fin (m+1)) (v : Components m k) :=
  J (k+2) (prepend i (prepend j v)) - J (k+2) (prepend j (prepend i v))

variable {W : Fields m X} {D : Fin (m+1) → Direction X}

lemma traceCommutator (hd : ∀ i, Shifts (D i) J i)
    (hs : ∀ k i j v, Triple J k (swap J k i j v))
    (k : ℕ) (i : Fin (m+1)) (v : Components m k) :
    ∃ u, (D i).D (traceJet J k v) u ∧
      Triple J (k+1) (u - traceJet J (k+1) (prepend i v)) := by
  refine ⟨_,(D i).sum (fun j => hd i (k+2) (prepend j (prepend j v))),?_⟩
  unfold traceJet
  rw [← Finset.sum_sub_distrib]
  apply Triple.sum
  intro j
  obtain ⟨z,hz,ht⟩ := (hs k i j v).diff (hd j)
  have he := (D j).unique hz ((D j).sub (hd j _ (prepend i (prepend j v)))
    (hd j _ (prepend j (prepend i v))))
  rw [he] at ht
  have h := (hs (k+1) i j (prepend j v)).add ht
  unfold swap at h
  rw [sub_add_sub_cancel] at h
  exact h

/-- Commute once past each of the two traced slots and once past time. -/
lemma differentiatedHeat (hd : ∀ i, Shifts (D i) J i)
    (hs : ∀ k i j v, Triple J k (swap J k i j v))
    (ht : ∀ k i v, ∃ u, (D i).D (W k v) u ∧
      Triple J (k+1) (W (k+1) (prepend i v) - u))
    (h0 : ∀ v, Triple J 0 (W 0 v - traceJet J 0 v)) :
    ∀ k v, Triple J k (W k v - traceJet J k v) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro w
    let i := w 0
    let v : Components m k := Fin.tail w
    have hw : prepend i v = w := Fin.cons_self_tail w
    rw [← hw]
    obtain ⟨a,ha,hA⟩ := ht k i v
    obtain ⟨b,hb,hB⟩ := traceCommutator hd hs k i v
    obtain ⟨z,hz,hZ⟩ := (ih v).diff (hd i)
    rw [(D i).unique hz ((D i).sub ha hb)] at hZ
    have h := (hA.add hZ).add hB
    rwa [sub_add_sub_cancel,sub_add_sub_cancel] at h

def normSq (J : Fields m X) (k : ℕ) := ∑ v, J k v * J k v

lemma normTime {d : Direction X} (h : ∀ k v, d.D (J k v) (W k v)) (k : ℕ) :
    d.D (normSq J k) ((2:ℝ) • ∑ v, J k v * W k v) := by
  rw [Finset.smul_sum]
  apply d.sum
  intro v
  simpa only [two_smul, mul_comm (W k v) (J k v)] using d.mul (h k v) (h k v)

def twice (d : Direction X) (a b : X → ℝ) := ∃ u, d.D a u ∧ d.D u b

lemma normSpatial (hd : ∀ i, Shifts (D i) J i) (k : ℕ) :
    ∃ L : Fin (m+1) → X → ℝ, (∀ i, twice (D i) (normSq J k) (L i)) ∧
      ∑ i, L i = (2:ℝ) • (normSq J (k+1) + ∑ v, J k v * traceJet J k v) := by
  let A := fun i (v : Components m k) => J (k+1) (prepend i v)
  let B := fun i (v : Components m k) => J (k+2) (prepend i (prepend i v))
  refine ⟨fun i => (2:ℝ) • ∑ v, (A i v * A i v + J k v * B i v),fun i => ?_,?_⟩
  · refine ⟨(2:ℝ) • ∑ v, J k v * A i v,?_,?_⟩
    · rw [Finset.smul_sum]
      apply (D i).sum
      intro v
      simpa only [two_smul,A,mul_comm (J (k+1) (prepend i v)) (J k v)] using
        (D i).mul (hd i k v) (hd i k v)
    · apply (D i).scale
      apply (D i).sum
      exact fun v => (D i).mul (hd i k v) (hd i _ (prepend i v))
  · rw [← Finset.smul_sum]
    simp only [Finset.sum_add_distrib]
    congr 2
    · unfold normSq
      erw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (2+k+1) => Fin (m+1))),
        Fintype.sum_prod_type]
      rfl
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm

lemma contractionBound {R : Components m k → X → ℝ} (hr : ∀ v, Triple J k (R v)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : X) (r : ℕ → ℝ), (∀ i, 0 ≤ r i) →
      (∀ i v, |J i v p| ≤ r i) →
      ∃ a b c : ℕ, a+b+c = k ∧
        |2 * ∑ v, J k v p * R v p| ≤ C * r k * r a * r b * r c := by
  choose B hb he using fun v => (hr v).bound
  refine ⟨2 * ∑ v, B v, mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hb i),
    fun p r hp hj => ?_⟩
  obtain ⟨a,b,c,h,hmax⟩ := largestProduct r k
  refine ⟨a,b,c,h,?_⟩
  have hn := mul_nonneg (mul_nonneg (hp a) (hp b)) (hp c)
  rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  calc
    _ ≤ 2 * ∑ v, (r k * (B v * (r a * r b * r c))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum fun v _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hj k v) (he v p r _ hj hn hmax) (abs_nonneg _) (hp k)
    _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul]; ring

end Algebra

open IndexGeometry.GEO12

theorem cubicOfFrame {X : Type} {J W : Fields m X} {D : Fin (m+1) → Direction X}
    {τ : Direction X} (hd : ∀ i, Shifts (D i) J i)
    (hw : ∀ k v, τ.D (J k v) (W k v))
    (hs : ∀ k i j v, Triple J k (swap J k i j v))
    (ht : ∀ k i v, ∃ u, (D i).D (W k v) u ∧
      Triple J (k+1) (W (k+1) (prepend i v) - u))
    (h0 : ∀ v, Triple J 0 (W 0 v - traceJet J 0 v))
    (lift : ∀ t ∈ Set.Ioo 0 T, ∀ x : M, ∃ p : X,
      (∀ k, normSq J k p = y k t x) ∧
      (∀ k u, τ.D (normSq J k) u →
        HasDerivAt (fun s => y k s x) (u p) t) ∧
      (∀ k (L : Fin (m+1) → X → ℝ), (∀ i, twice (D i) (normSq J k) (L i)) →
        (∑ i, L i) p = Geometry.laplacian (g t) (y k t) x)) : Cubic T g y := by
  intro k
  obtain ⟨C,hC,h⟩ := contractionBound (differentiatedHeat hd hs ht h0 k)
  refine ⟨C,hC,fun t htime x => ?_⟩
  obtain ⟨p,hp,htime',hlap⟩ := lift t htime x
  obtain ⟨L,hL,e⟩ := normSpatial hd k
  refine ⟨_,(htime' k _ (normTime hw k)).hasDerivWithinAt,?_⟩
  have hj (i : ℕ) (v : Components m i) : |J i v p| ≤ Real.sqrt (y i t x) := by
    rw [← hp, normSq, Finset.sum_apply]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,pow_two]
    exact Finset.single_le_sum (f := fun w => J i w p * J i w p)
      (fun w _ => mul_self_nonneg _) (Finset.mem_univ v)
  obtain ⟨a,b,c,habc,hb⟩ := h p (fun i => Real.sqrt (y i t x)) (fun _ => Real.sqrt_nonneg _) hj
  refine ⟨a,b,c,habc,?_⟩
  rw [← hlap k L hL,e,← hp (k+1)]
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply]
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] at hb
  convert hb using 2
  ring

section FrameEquations
variable {X : Type} {J W : Fields m X} {D : Fin (m+1) → Direction X}

abbrev II (J : Fields m X) (i j : Fin (m+1)) := J 0 ![i,j]

def mean (J : Fields m X) := ∑ a, II J a a
def meanD (J : Fields m X) (i : Fin (m+1)) :=
  ∑ a, J 1 (prepend i ![a,a])

/-- The vertical rotation applied to all covariant slots. -/
def rotate (J : Fields m X) (k : ℕ) (v : Components m k)
    (R : Fin (m+1) → Fin (m+1) → X → ℝ) :=
  ∑ l, ∑ b, R (v l) b * J k (Function.update v l b)

def gaussRotation (J : Fields m X) (i j a b : Fin (m+1)) :=
  II J i a * II J j b - II J j a * II J i b

def temporalRotation (J : Fields m X) (i a b : Fin (m+1)) :=
  meanD J a * II J i b - meanD J b * II J i a

def timeError (J : Fields m X) (k : ℕ) (i : Fin (m+1)) (v : Components m k) :=
  (∑ b, mean J * II J i b * J (k+1) (prepend b v)) +
    rotate J k v (temporalRotation J i)

lemma rotationTriple (J : Fields m X) (k : ℕ) (i j : Fin (m+1)) (v : Components m k) :
    Triple J k (rotate J k v (gaussRotation J i j)) := by
  unfold rotate
  apply Triple.sum
  intro l
  apply Triple.sum
  intro b
  rw [gaussRotation,sub_mul]
  exact Triple.sub (.term (by omega) _ _ _) (.term (by omega) _ _ _)

lemma timeTriple (J : Fields m X) (k : ℕ) (i : Fin (m+1)) (v : Components m k) :
    Triple J (k+1) (timeError J k i v) := by
  apply Triple.add
  · apply Triple.sum
    intro b
    rw [mean,Finset.sum_mul,Finset.sum_mul]
    apply Triple.sum
    intro a
    exact .term (by omega) _ _ _
  · apply Triple.sum
    intro l
    apply Triple.sum
    intro b
    simp only [temporalRotation,meanD,sub_mul,Finset.sum_mul]
    apply Triple.sub
    · apply Triple.sum
      intro a
      exact .term (by omega) _ _ _
    · apply Triple.sum
      intro a
      exact .term (by omega) _ _ _

lemma baseTriple (J : Fields m X) (v : Components m 0) :
    Triple J 0 (normSq J 0 * J 0 v) := by
  rw [normSq,Finset.sum_mul]
  apply Triple.sum
  intro a
  exact .term (by omega) _ _ _

lemma heatOfRotations (hd : ∀ i, Shifts (D i) J i)
    (hs : ∀ k i j v, swap J k i j v = rotate J k v (gaussRotation J i j))
    (ht : ∀ k i v, (D i).D (W k v) (W (k+1) (prepend i v) - timeError J k i v))
    (h0 : ∀ v, W 0 v = traceJet J 0 v + normSq J 0 * J 0 v) :
    ∀ k v, Triple J k (W k v - traceJet J k v) := by
  apply differentiatedHeat hd
  · intro k i j v
    rw [hs]
    exact rotationTriple _ _ _ _ _
  · intro k i v
    refine ⟨_,ht k i v,?_⟩
    rw [sub_sub_cancel]
    exact timeTriple _ _ _ _
  · intro v
    rw [h0,add_sub_cancel_left]
    exact baseTriple _ _

end FrameEquations
section Lower
variable {t : ℝ} {x : M} {N : ℝ → M → Ambient m}

lemma covectorProduct (r : ℝ → Cotangent M x)
    {A : ℝ → Tangent M x} {a : Tangent M x} (ha : HasDerivAt A a t)
    (B : Tangent M x → ℝ)
    (hb : ∀ v, HasDerivAt (fun s => r s v) (B v) t) :
    HasDerivAt (fun s => r s (A s)) (B (A t) + r t a) t := by
  let : NormedAddCommGroup (Tangent M x) := inferInstanceAs (NormedAddCommGroup (Model M))
  let : NormedSpace ℝ (Tangent M x) := inferInstanceAs (NormedSpace ℝ (Model M))
  let R := fun s => (r s).toContinuousLinearMap
  have hr : DifferentiableAt ℝ R t := by
    have he : R = fun s => ∑ j, r s (basis x j) •
        ((basis x).coord j).toContinuousLinearMap := by
      funext s
      apply ContinuousLinearMap.ext
      intro v
      change r s v = _
      conv_lhs => rw [← (basis x).sum_repr v]
      simp only [map_sum,map_smul,smul_eq_mul,sum_apply,
        smul_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [he]
    exact DifferentiableAt.fun_sum fun i _ =>
      (hb (basis x i)).differentiableAt.smul_const _
  have e := (hb (A t)).unique (hr.hasDerivAt.clm_apply (hasDerivAt_const t (A t)))
  rw [map_zero,add_zero] at e
  rw [e]
  exact hr.hasDerivAt.clm_apply ha

lemma formSharp (g : RiemannianMetric M) (f : M → Ambient m) (n : Ambient m)
    (u v : Tangent M x) :
    g.g x u (sharp g x (fun w => flowSecondForm f x n w v)) = flowSecondForm f x n u v := by
  let L : Cotangent M x :=
    (innerSL ℝ n).toLinearMap.comp
      (mfderiv M.model 𝓘(ℝ,Ambient m) (fun y => differential f y (extend x v y)) x).toLinearMap
  have he : (fun w => flowSecondForm f x n w v) = ⇑L := by
    funext w
    exact real_inner_comm _ _
  rw [he]
  exact (TensorCalculus.metricDual M g x L u).trans (congrFun he u).symm

lemma jetSharp (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (ht : t ∈ Ico 0 T) (hn : LocalNormal F (Ico 0 T) t x N)
    (u v : Tangent M x) :
    let L := fun w => traceMetric (g t) x fun a b =>
      jet (g t) (F t) (N t) 2 x ![a,b,w,v]
    (g t).g x u (sharp (g t) x L) = L u := by
  obtain ⟨A,ha⟩ := jetMultilinear hf hp hg t ht x N hn 2
  let P := fun a b => A.toLinearMap ![a,b,u,v] 2
  have he (a b w : Tangent M x) :
      P a b w = jet (g t) (F t) (N t) 2 x ![a,b,w,v] := by
    rw [← ha]
    change A (Function.update ![a,b,u,v] 2 w) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  let L : Cotangent M x := ∑ i, ∑ j, (gram (g t) x (basis x))⁻¹ i j • P (basis x i) (basis x j)
  have e : (fun w => traceMetric (g t) x fun a b =>
      jet (g t) (F t) (N t) 2 x ![a,b,w,v]) = ⇑L := by
    funext w
    simp only [L,traceMetric,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,he]
  dsimp only
  rw [e]
  exact (TensorCalculus.metricDual M (g t) x L u).trans (congrFun e u).symm

theorem loweredEvolution (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hev : Evolution F (Ico 0 T) g)
    (ht : t ∈ Ioo 0 T) (hn : LocalNormal F (Ico 0 T) t x N) (u v : Tangent M x) :
    let A := sharp (g t) x (fun w => flowSecondForm (F t) x (N t x) w v)
    let L := traceMetric (g t) x fun a b => jet (g t) (F t) (N t) 2 x ![a,b,u,v]
    HasDerivAt (fun s => flowSecondForm (F s) x (N s x) u v)
      (-2 * scalarMean (F t) x (N t x) * flowSecondForm (F t) x (N t x) u A +
       (L + energy (g t) (F t) (N t) 0 x * flowSecondForm (F t) x (N t x) u v)) t := by
  have hi : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
  have hI := Ico_mem_nhds ht.1 ht.2
  have huv (w : Tangent M x) : HasDerivAt (fun s => (g s).g x u w)
      (-2 * scalarMean (F t) x (N t x) * flowSecondForm (F t) x (N t x) u w) t := by
    apply ((MeanVariation.metricLaw hf.2 hp t hi x (N t x)
      (hn.2.self_of_nhdsWithin ⟨hi,trivial⟩) u w).hasDerivAt hI).congr_of_eventuallyEq
    filter_upwards [hI] with s hs
    exact hg s hs x u w
  let : NormedAddCommGroup (Tangent M x) := inferInstanceAs (NormedAddCommGroup (Model M))
  let : NormedSpace ℝ (Tangent M x) := inferInstanceAs (NormedSpace ℝ (Model M))
  have ha := covectorProduct (fun s => (g s).g x u) ((hev t hi x N hn v).hasDerivAt hI) _ huv
  simp only [map_add,map_smul,smul_eq_mul,formSharp,jetSharp hf hp hg hi hn] at ha
  exact ha

open private formRep sliceRep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

lemma formSymm (hf : closedMCF (Ico 0 T) F) (ht : t ∈ Ico 0 T)
    (n : Ambient m) (u v : Tangent M x) :
    flowSecondForm (F t) x n u v = flowSecondForm (F t) x n v u := by
  have h := sliceRep hf.2 ht x
  rw [formRep h,formRep h,h.isSymmSndFDerivAt (by simp) (components x x u) (components x x v)]

def shape (g : RiemannianMetric M) (f : M → Ambient m) (n : Ambient m) (v : Tangent M x) :=
  sharp g x (fun w => flowSecondForm f x n w v)

lemma formProduct {U : ℝ → Tangent M x} {u : Tangent M x}
    (hu : HasDerivAt U u t) (V : ℝ → Tangent M x) (B : Tangent M x → ℝ)
    (hb : ∀ w, HasDerivAt (fun s => flowSecondForm (F s) x (N s x) w (V s)) (B w) t) :
    HasDerivAt (fun s => flowSecondForm (F s) x (N s x) (U s) (V s))
      (B (U t) + flowSecondForm (F t) x (N t x) u (V t)) t := by
  let r := fun s => (innerSL ℝ (N s x)).toLinearMap.comp
    (mfderiv M.model 𝓘(ℝ,Ambient m) (fun y => differential (F s) y (extend x (V s) y)) x).toLinearMap
  have e (s : ℝ) (w : Tangent M x) : r s w = flowSecondForm (F s) x (N s x) w (V s) :=
    real_inner_comm (differential (fun y => differential (F s) y (extend x (V s) y)) x w) (N s x)
  have h := covectorProduct (x := x) r hu B (by simp only [e]; exact hb)
  simpa only [e] using h

/-- In a temporally parallel frame the metric variation cancels exactly. -/
theorem frameEvolution (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hev : Evolution F (Ico 0 T) g)
    (ht : t ∈ Ioo 0 T) (hn : LocalNormal F (Ico 0 T) t x N)
    {U V : ℝ → Tangent M x}
    (hu : HasDerivAt U (scalarMean (F t) x (N t x) • shape (g t) (F t) (N t x) (U t)) t)
    (hv : HasDerivAt V (scalarMean (F t) x (N t x) • shape (g t) (F t) (N t x) (V t)) t) :
    HasDerivAt (fun s => flowSecondForm (F s) x (N s x) (U s) (V s))
      (traceMetric (g t) x (fun a b => jet (g t) (F t) (N t) 2 x ![a,b,U t,V t]) +
        energy (g t) (F t) (N t) 0 x * flowSecondForm (F t) x (N t x) (U t) (V t)) t := by
  have hi : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
  let h := flowSecondForm (F t) x (N t x)
  let S : Tangent M x → Tangent M x := shape (g t) (F t) (N t x)
  let H := scalarMean (F t) x (N t x)
  let L := fun u => traceMetric (g t) x fun a b => jet (g t) (F t) (N t) 2 x ![a,b,u,V t]
  let E := energy (g t) (F t) (N t) 0 x
  let B := fun u => -2 * H * h u (S (V t)) + (L u + E * h u (V t))
  have d (u : Tangent M x) : HasDerivAt
      (fun s => flowSecondForm (F s) x (N s x) u (V s)) (B u + h (H • S (V t)) u) t := by
    apply (formProduct (F := F) (N := N) hv (fun _ => u) (fun v =>
      -2 * H * h u (S v) + (traceMetric (g t) x (fun a b =>
        jet (g t) (F t) (N t) 2 x ![a,b,u,v]) + E * h u v)) ?_).congr_of_eventuallyEq
    · filter_upwards [Ico_mem_nhds ht.1 ht.2] with s hs
      exact formSymm hf hs _ _ _
    · intro v
      apply (loweredEvolution hf hp hg hev ht hn u v).congr_of_eventuallyEq
      filter_upwards [Ico_mem_nhds ht.1 ht.2] with s hs
      exact formSymm hf hs _ _ _
  have he (a b : Tangent M x) : (g t).g x a (S b) = h a b := formSharp _ _ _ _ _
  have sym (a b : Tangent M x) : h a b = h b a := formSymm hf hi _ _ _
  have hc (u v : Tangent M x) : h (H • S v) u = H * h u (S v) := by
    rw [← he,map_smul,LinearMap.smul_apply,smul_eq_mul,he,sym (S v) u]
  have hd := formProduct (F := F) (N := N) hu V _ d
  change HasDerivAt _ (B (U t) + h (H • S (V t)) (U t) + h (H • S (U t)) (V t)) t at hd
  have hs : h (V t) (S (U t)) = h (U t) (S (V t)) := by
    rw [sym (V t),← he,(g t).symm,he,sym (S (V t))]
  rw [hc,hc,hs] at hd
  unfold B at hd
  convert hd using 1
  change L (U t) + E * h (U t) (V t) = _
  ring
end Lower

section Frames
variable {x : M} {G : RiemannianMetric M} {e : Fin (m+1) → Tangent M x}

def Parseval (G : RiemannianMetric M) (e : Fin (m+1) → Tangent M x) :=
  ∀ a b : Cotangent M x, traceMetric G x (fun u v => a u * b v) = ∑ i, a (e i) * b (e i)

def projected (G : RiemannianMetric M) (f : M → Ambient m) (x : M) (i : Fin (m+1)) :=
  sharp G x (fun v => ⟪orth m i,differential f x v⟫_ℝ)

lemma projectedParseval {f : M → Ambient m} {n : Ambient m} (hf : hypersurface f)
    (hg : ∀ u v, G.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (hn : unitNormal f x n) : Parseval G (projected G f x) := by
  let L := fun a : Cotangent M x => innerSL ℝ (differential f x (sharp G x a))
  have hl (a : Cotangent M x) (u : Tangent M x) : L a (differential f x u) = a u := by
    change ⟪differential f x (sharp G x a),differential f x u⟫_ℝ = _
    rw [← hg,G.symm,TensorCalculus.metricDual]
  have he (a : Cotangent M x) (i : Fin (m+1)) : L a (orth m i) = a (projected G f x i) := by
    let b : Cotangent M x := (innerSL ℝ (orth m i)).toLinearMap.comp
      (mfderiv M.model 𝓘(ℝ,Ambient m) f x).toLinearMap
    change ⟪differential f x (sharp G x a),orth m i⟫_ℝ = a (sharp G x b)
    rw [← TensorCalculus.metricDual M G x a,G.symm,TensorCalculus.metricDual]
    exact real_inner_comm _ _
  intro a b
  have ht := traceRank hf hg hn (L a) (L b) (hn.2 _)
  simpa only [hl,he] using ht

lemma Parseval.trace (hp : Parseval G e) (B : Tangent M x → Tangent M x → ℝ)
    (hl : ∀ v, ∃ a : Cotangent M x, ∀ u, a u = B u v)
    (hr : ∀ u, ∃ b : Cotangent M x, ∀ v, b v = B u v) :
    traceMetric G x B = ∑ i, B (e i) (e i) := by
  choose A hA using hl
  let C := fun j (u v : Tangent M x) => A (basis x j) u * (basis x).coord j v
  have he (u v : Tangent M x) : B u v = ∑ j, C j u v := by
    obtain ⟨b,hb⟩ := hr u
    rw [← hb]
    conv_lhs => rw [← (basis x).sum_repr v]
    simp only [map_sum,map_smul,smul_eq_mul]
    simp only [hb,C,hA]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  conv_lhs => rw [show B = fun u v => ∑ j, C j u v from funext fun u => funext (he u)]
  rw [traceSum C]
  simp_rw [he]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (m+1)))]
  exact Finset.sum_congr rfl fun j _ => hp _ _

abbrev Multi (x : M) (k : ℕ) := MultilinearMap ℝ (fun _ : Fin k => Tangent M x) ℝ

def evalHead {k : ℕ} (A : Multi x (k+1)) (v : Fin k → Tangent M x) : Cotangent M x :=
  { toFun := fun u => A.curryLeft u v
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }

lemma Parseval.pair (hp : Parseval G e) (k : ℕ) (A B : Multi x k) :
    MeanBounds.pairing G x k A B =
      ∑ v : Fin k → Fin (m+1), A (e ∘ v) * B (e ∘ v) := by
  induction k with
  | zero =>
    rw [MeanBounds.pairing,Fintype.sum_unique]
    exact congrArg₂ (fun u v => A u * B v) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  | succ k ih =>
    let C := fun (w : Fin k → Fin (m+1)) (u v : Tangent M x) =>
      evalHead A (e ∘ w) u * evalHead B (e ∘ w) v
    rw [MeanBounds.pairing]
    trans traceMetric G x fun u v => ∑ w, C w u v
    · apply congrArg (traceMetric G x)
      funext u v
      exact ih (A.curryLeft u) (B.curryLeft v)
    rw [traceSum C,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Fin (m+1))),
      Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := Fin (m+1)))]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine (hp (evalHead A (e ∘ w)) (evalHead B (e ∘ w))).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = A (e ∘ Fin.cons i w) * B (e ∘ Fin.cons i w)
    rw [Fin.comp_cons]
    rfl

variable {t : ℝ} {N : ℝ → M → Ambient m}

theorem frameEnergy (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (ht : t ∈ Ico 0 T) (hn : LocalNormal F (Ico 0 T) t x N)
    (he : Parseval (g t) e) (k : ℕ) :
    energy (g t) (F t) (N t) k x = ∑ v : Components m k,
      jet (g t) (F t) (N t) k x (e ∘ v) * jet (g t) (F t) (N t) k x (e ∘ v) := by
  obtain ⟨A,ha⟩ := jetMultilinear hf hp hg t ht x N hn k
  unfold energy
  rw [← funext ha]
  exact he.pair _ A A

theorem frameTrace (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (ht : t ∈ Ico 0 T) (hn : LocalNormal F (Ico 0 T) t x N)
    (he : Parseval (g t) e) (k : ℕ) (v : Components m k) :
    traceMetric (g t) x (fun a b => jet (g t) (F t) (N t) (k+2) x
      (Fin.cons a (Fin.cons b (e ∘ v)))) =
    ∑ i, jet (g t) (F t) (N t) (k+2) x (e ∘ prepend i (prepend i v)) := by
  obtain ⟨A,ha⟩ := jetMultilinear hf hp hg t ht x N hn (k+2)
  rw [← funext ha]
  simp only [prepend,Fin.comp_cons]
  apply he.trace
  · exact fun b => ⟨evalHead A (Fin.cons b (e ∘ v)),fun _ => rfl⟩
  · exact fun a => ⟨evalHead (A.curryLeft a) (e ∘ v),fun _ => rfl⟩

end Frames

/-- Interior spacetime points with a local normal and a possibly redundant
Parseval frame. Projecting the ambient basis gives such a frame. -/
structure Point (F : ℝ → M → Ambient m) (T : ℝ) (g : ℝ → RiemannianMetric M) where
  t : ℝ
  ht : t ∈ Ioo 0 T
  x : M
  N : ℝ → M → Ambient m
  hn : LocalNormal F (Ico 0 T) t x N
  e : Fin (m+1) → Tangent M x
  he : Parseval (g t) e

lemma Point.mem (p : Point F T g) : p.t ∈ Ico 0 T := ⟨p.ht.1.le,p.ht.2⟩

def componentsAt (F : ℝ → M → Ambient m) (T : ℝ) (g : ℝ → RiemannianMetric M) :
    Fields m (Point F T g) := fun k v p =>
  jet (g p.t) (F p.t) (p.N p.t) k p.x (p.e ∘ v)

lemma liftEnergy (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (k : ℕ) :
    normSq (componentsAt F T g) k = fun p => y k p.t p.x := by
  funext p
  rw [(hy p.t p.mem p.x).2 p.N p.hn,frameEnergy hf hp hg p.mem p.hn p.he,normSq,
    Finset.sum_apply]
  rfl

def AlongTime (p : Point F T g) (E : ℝ → Fin (m+1) → Tangent M p.x) :=
  E p.t = p.e ∧ ∀ i, HasDerivAt (fun s => E s i)
    (scalarMean (F p.t) p.x (p.N p.t p.x) •
      shape (g p.t) (F p.t) (p.N p.t p.x) (E p.t i)) p.t

def timeComponent (p : Point F T g) (E : ℝ → Fin (m+1) → Tangent M p.x)
    (k : ℕ) (v : Components m k) (s : ℝ) :=
  jet (g s) (F s) (p.N s) k p.x (E s ∘ v)

theorem baseComponent (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hev : Evolution F (Ico 0 T) g)
    (p : Point F T g) (E : ℝ → Fin (m+1) → Tangent M p.x) (hE : AlongTime p E)
    (v : Components m 0) :
    let J := componentsAt F T g
    HasDerivAt (timeComponent p E 0 v) (traceJet J 0 v p + normSq J 0 p * J 0 v p) p.t := by
  have h := frameEvolution hf hp hg hev p.ht p.hn
    (U := fun s => E s (v 0)) (V := fun s => E s (v 1)) (hE.2 _) (hE.2 _)
  have ht := frameTrace hf hp hg p.mem p.hn p.he 0 v
  have he (a b : Tangent M p.x) : Fin.cons a (Fin.cons b (p.e ∘ v)) =
      ![a,b,p.e (v 0),p.e (v 1)] := by
    funext i
    fin_cases i <;> rfl
  simp_rw [he] at ht
  rw [hE.1,ht,frameEnergy hf hp hg p.mem p.hn p.he] at h
  dsimp only
  rw [traceJet,normSq,Finset.sum_apply,Finset.sum_apply]
  exact h

section Reduction
local notation "J" => componentsAt F T g

/-- It suffices to construct horizontal derivatives with the two frame
brackets and the ordinary trace identity on lifted scalars. -/
theorem cubicOfTransport (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (hev : Evolution F (Ico 0 T) g)
    (D : Fin (m+1) → Direction (Point F T g)) (τ : Direction (Point F T g))
    (W : Fields m (Point F T g))
    (hd : ∀ i, Shifts (D i) J i)
    (hw : ∀ k v, τ.D (J k v) (W k v))
    (hpar : ∀ p : Point F T g, ∃ E, AlongTime p E ∧ ∀ v,
      HasDerivAt (timeComponent p E 0 v) (W 0 v p) p.t)
    (hs : ∀ k i j v, swap J k i j v = rotate J k v (gaussRotation J i j))
    (ht : ∀ k i v, (D i).D (W k v) (W (k+1) (prepend i v) - timeError J k i v))
    (hτ : ∀ k u, τ.D (fun p => y k p.t p.x) u →
      ∀ p, HasDerivAt (fun s => y k s p.x) (u p) p.t)
    (hl : ∀ k (L : Fin (m+1) → Point F T g → ℝ),
      (∀ i, twice (D i) (fun p => y k p.t p.x) (L i)) →
      ∀ p, (∑ i, L i) p = laplacian (g p.t) (y k p.t) p.x) :
    Cubic T g y := by
  apply cubicOfFrame hd hw
  · intro k i j v
    rw [hs]
    exact rotationTriple _ _ _ _ _
  · intro k i v
    refine ⟨_,ht k i v,?_⟩
    rw [sub_sub_cancel]
    exact timeTriple _ _ _ _
  · intro v
    have he : W 0 v = traceJet J 0 v + normSq J 0 * J 0 v := by
      funext p
      obtain ⟨E,hE,h⟩ := hpar p
      exact (h v).unique (baseComponent hf hp hg hev p E hE v)
    rw [he,add_sub_cancel_left]
    exact baseTriple _ _
  · intro t htime x
    have hi : t ∈ Ico 0 T := ⟨htime.1.le,htime.2⟩
    obtain ⟨N,hn⟩ := (hy t hi x).1
    let p : Point F T g := ⟨t,htime,x,N,hn,projected (g t) (F t) x,
      projectedParseval (hf.2.2.2.2 t hi).1 (hg t hi x) (hn.2.self_of_nhdsWithin ⟨hi,trivial⟩)⟩
    refine ⟨p,fun k => congrFun (liftEnergy hf hp hg hy k) p,?_,?_⟩
    · intro k u hu
      rw [liftEnergy hf hp hg hy] at hu
      exact hτ k u hu p
    · intro k L hL
      rw [liftEnergy hf hp hg hy] at hL
      exact hl k L hL p
end Reduction


section MovingPlane
variable {x : M} {G : RiemannianMetric M} {f : M → Ambient m}
    {n n' : Ambient m} {e : Fin (m+1) → Tangent M x}

def pullVector (G : RiemannianMetric M) (f : M → Ambient m) (x : M) (z : Ambient m) :=
  sharp G x (fun v => ⟪z,differential f x v⟫_ℝ)

lemma pullDual (z : Ambient m) (v : Tangent M x) :
    G.g x v (pullVector G f x z) = ⟪z,differential f x v⟫_ℝ :=
  TensorCalculus.metricDual M G x ((innerSL ℝ z).toLinearMap.comp
    (mfderiv M.model 𝓘(ℝ,Ambient m) f x).toLinearMap) v

lemma pushPull (hf : hypersurface f)
    (hg : ∀ u v, G.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (hn : unitNormal f x n) (z : Ambient m) (hz : ⟪z,n⟫_ℝ = 0) :
    differential f x (pullVector G f x z) = z := by
  have h := parallelNormal hf hn (z - differential f x (pullVector G f x z))
    (fun v => by rw [inner_sub_right,← hg,pullDual,real_inner_comm]; exact sub_self _)
  rw [real_inner_comm,inner_sub_left,hz,hn.2,sub_zero,zero_smul,sub_eq_zero] at h
  exact h.symm

lemma traceDual (G : RiemannianMetric M) (a b : Cotangent M x) :
    traceMetric G x (fun u v => a u * b v) = a (sharp G x b) := by
  simp only [traceMetric,sharp,map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Parseval.ambient (he : Parseval G e) (hf : hypersurface f)
    (hg : ∀ u v, G.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (hn : unitNormal f x n) (z w : Ambient m) (hw : ⟪w,n⟫_ℝ = 0) :
    ∑ i, ⟪z,differential f x (e i)⟫_ℝ * ⟪w,differential f x (e i)⟫_ℝ = ⟪z,w⟫_ℝ := by
  let c := fun a : Ambient m => (innerSL ℝ a).toLinearMap.comp
    (mfderiv M.model 𝓘(ℝ,Ambient m) f x).toLinearMap
  refine (he (c z) (c w)).symm.trans ((traceDual _ _ _).trans ?_)
  change ⟪z,differential f x (pullVector G f x w)⟫_ℝ = _
  rw [pushPull hf hg hn w hw]

/-- Restriction of reflection in the bisecting hyperplane to the old tangent plane. -/
def slide (n n' z : Ambient m) :=
  z - (⟪z,n'⟫_ℝ / (1 + ⟪n,n'⟫_ℝ)) • (n + n')

lemma slide_perp (hn' : ‖n'‖ = 1) (hd : 1 + ⟪n,n'⟫_ℝ ≠ 0) (z : Ambient m) :
    ⟪slide n n' z,n'⟫_ℝ = 0 := by
  rw [slide,inner_sub_left,real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,hn',
    one_pow,add_comm _ (1:ℝ),div_mul_cancel₀ _ hd,sub_self]

lemma slide_adjoint (z w : Ambient m) (hz : ⟪z,n⟫_ℝ = 0) (hw : ⟪w,n'⟫_ℝ = 0) :
    ⟪slide n' n w,z⟫_ℝ = ⟪w,slide n n' z⟫_ℝ := by
  simp only [slide,inner_sub_right,real_inner_smul_right,
    inner_add_right,real_inner_comm z,real_inner_comm n n',hz,hw]
  ring

lemma slide_inverse (hd : 1 + ⟪n,n'⟫_ℝ ≠ 0) (z : Ambient m)
    (hz : ⟪z,n⟫_ℝ = 0) (hn : ‖n‖ = 1) : slide n' n (slide n n' z) = z := by
  have h : ⟪slide n n' z,n⟫_ℝ = -⟪z,n'⟫_ℝ := by
    rw [slide,inner_sub_left,real_inner_smul_left,inner_add_left,real_inner_self_eq_norm_sq,hn,
      one_pow,real_inner_comm n n',div_mul_cancel₀ _ hd,hz,zero_sub]
  rw [slide,h,real_inner_comm n n',add_comm n' n,neg_div,neg_smul,sub_neg_eq_add,slide,
    sub_add_cancel]

lemma Parseval.ofAmbient
    (hg : ∀ u v, G.g x u v = ⟪differential f x u,differential f x v⟫_ℝ)
    (hn : unitNormal f x n)
    (h : ∀ z w : Ambient m, ⟪z,n⟫_ℝ = 0 → ⟪w,n⟫_ℝ = 0 →
      ∑ i, ⟪z,differential f x (e i)⟫_ℝ * ⟪w,differential f x (e i)⟫_ℝ = ⟪z,w⟫_ℝ) :
    Parseval G e := by
  intro a b
  have ha (c : Cotangent M x) (v : Tangent M x) :
      ⟪differential f x (sharp G x c),differential f x v⟫_ℝ = c v := by
    rw [← hg,G.symm,TensorCalculus.metricDual]
  rw [traceDual]
  simpa only [ha] using (h _ _ (hn.2 (sharp G x a)) (hn.2 (sharp G x b))).symm

end MovingPlane

namespace Point
variable (p : Point F T g)
def normal := p.N p.t p.x
def push (i : Fin (m+1)) := differential (F p.t) p.x (p.e i)

lemma unit : unitNormal (F p.t) p.x p.normal :=
  p.hn.2.self_of_nhdsWithin ⟨p.mem,trivial⟩

def moved (s : ℝ) (z : M) (i : Fin (m+1)) :=
  pullVector (g s) (F s) z (slide p.normal (p.N s z) (p.push i))

lemma moved_push (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    {s : ℝ} (hs : s ∈ Ico 0 T) {z : M} (hn : unitNormal (F s) z (p.N s z))
    (hd : 1 + ⟪p.normal,p.N s z⟫_ℝ ≠ 0) (i : Fin (m+1)) :
    differential (F s) z (p.moved s z i) = slide p.normal (p.N s z) (p.push i) :=
  pushPull (hf.2.2.2.2 s hs).1 (hg s hs z) hn _ (slide_perp hn.1 hd _)

lemma moved_parseval (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    {s : ℝ} (hs : s ∈ Ico 0 T) {z : M} (hn : unitNormal (F s) z (p.N s z))
    (hd : 1 + ⟪p.normal,p.N s z⟫_ℝ ≠ 0) : Parseval (g s) (p.moved s z) := by
  apply Parseval.ofAmbient (hg s hs z) hn
  intro a b ha hb
  have hd' : 1 + ⟪p.N s z,p.normal⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact hd
  have hz (i) : ⟪p.push i,p.normal⟫_ℝ = 0 := p.unit.2 _
  simp only [p.moved_push hf hg hs hn hd,← slide_adjoint _ _ (hz _) ha,
    ← slide_adjoint _ _ (hz _) hb]
  have h := p.he.ambient (hf.2.2.2.2 p.t p.mem).1 (hg p.t p.mem p.x) p.unit
    (slide (p.N s z) p.normal a) _ (slide_perp p.unit.1 hd' b)
  refine h.trans ?_
  rw [slide_adjoint _ _ (slide_perp p.unit.1 hd' b) ha,slide_inverse hd' b hb hn.1]

lemma slide_self (i : Fin (m+1)) : slide p.normal p.normal (p.push i) = p.push i := by
  rw [slide,show ⟪p.push i,p.normal⟫_ℝ = 0 from p.unit.2 _,zero_div,zero_smul,sub_zero]

lemma moved_self (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g) :
    p.moved p.t p.x = p.e := by
  funext i
  have hd : 1 + ⟪p.normal,p.normal⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq,p.unit.1]; norm_num
  apply (hf.2.2.2.2 p.t p.mem).1.2.2.2 p.x
  exact (p.moved_push hf hg p.mem p.unit hd i).trans (p.slide_self i)

end Point

section Lift
variable (p : Point F T g)
local notation "J" => componentsAt F T g

def Point.Matches (z : ℝ × M) (q : Point F T g) :=
  q.t = z.1 ∧ q.x = z.2 ∧ q.normal = p.N z.1 z.2 ∧
    (∀ i, q.push i = slide p.normal (p.N z.1 z.2) (p.push i)) ∧
    ∀ k v, J k v q = jet (g z.1) (F z.1) (p.N z.1) k z.2 (p.moved z.1 z.2 ∘ v)

lemma Point.interior : Ico 0 T ×ˢ (univ : Set M) ∈ 𝓝 (p.t,p.x) :=
  prod_mem_nhds (Ico_mem_nhds p.ht.1 p.ht.2) univ_mem

lemma Point.normalAt : ContMDiffAt (𝓘(ℝ,ℝ).prod M.model) 𝓘(ℝ,Ambient m) ∞
    (Function.uncurry p.N) (p.t,p.x) := p.hn.1.contMDiffAt p.interior

lemma Point.matchesNear (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) :
    ∀ᶠ z in 𝓝 (p.t,p.x), ∃ q, p.Matches z q := by
  have hd : 1 + ⟪p.normal,p.normal⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq,p.unit.1]; norm_num
  have hc : ContinuousAt (fun z : ℝ × M => 1 + ⟪p.normal,p.N z.1 z.2⟫_ℝ) (p.t,p.x) :=
    continuousAt_const.add (continuousAt_const.inner p.normalAt.continuousAt)
  obtain ⟨_,_,hdiff⟩ := ambientDerivative hf.2 p.mem p.hn (A := p.N) p.hn.1
  have ht : ∀ᶠ z : ℝ × M in 𝓝 (p.t,p.x), z.1 ∈ Ioo 0 T :=
    continuousAt_fst.eventually (isOpen_Ioo.mem_nhds p.ht)
  have hs := nearSlice p.hn.2
  rw [nhdsWithin_eq_nhds.mpr p.interior] at hdiff hs
  filter_upwards [ht,hc.eventually_ne hd,hdiff,hs] with z hz hnz hd' hnear
  have hi : z.1 ∈ Ico 0 T := ⟨hz.1.le,hz.2⟩
  obtain ⟨R,hR⟩ := (hy z.1 hi z.2).1
  have hsign : ∃ P, LocalNormal F (Ico 0 T) z.1 z.2 P ∧ P z.1 =ᶠ[𝓝 z.2] p.N z.1 := by
    rcases germSign hf.2 hi (N := p.N) hnear hd'.1.continuousAt hR with h|h
    · exact ⟨R,hR,h⟩
    refine ⟨-R,⟨regComp (A := R) hR.1 (b := fun v => -v) contDiff_id.neg,?_⟩,?_⟩
    · filter_upwards [hR.2] with q hq
      exact (MeanVariation.reversal hq).1
    · filter_upwards [h] with y hy'
      change -R z.1 y = _
      rw [hy',Pi.neg_apply,neg_neg]
  obtain ⟨P,hP,hgerm⟩ := hsign
  have hu := hnear.self_of_nhds
  refine ⟨⟨z.1,hz,z.2,P,hP,p.moved z.1 z.2,p.moved_parseval hf hg hi hu hnz⟩,
    rfl,rfl,hgerm.eq_of_nhds,p.moved_push hf hg hi hu hnz,fun k v => ?_⟩
  exact congrFun (jet_congr (g z.1) (F z.1) k hgerm) _

def Point.lift (z : ℝ × M) : Point F T g := by
  classical
  exact if z = (p.t,p.x) then p else if h : ∃ q, p.Matches z q then h.choose else p

@[simp] lemma Point.lift_self : p.lift (p.t,p.x) = p := by simp [Point.lift]

lemma Point.lift_near (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) :
    ∀ᶠ z in 𝓝 (p.t,p.x), p.Matches z (p.lift z) := by
  filter_upwards [p.matchesNear hf hg hy] with z hz
  by_cases h : z = (p.t,p.x)
  · subst z
    rw [p.lift_self]
    refine ⟨rfl,rfl,rfl,fun i => (p.slide_self i).symm,fun k v => ?_⟩
    simp only [p.moved_self hf hg]
    rfl
  · simpa only [Point.lift,if_neg h,dif_pos hz] using hz.choose_spec

lemma Point.component_near (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (k : ℕ) (v : Components m k)
    {A : ℝ → M → Arr m (2+k)}
    (he : ∀ᶠ z in 𝓝[Ico 0 T ×ˢ univ] (p.t,p.x), Tangential (p.N z.1 z.2) (A z.1 z.2) ∧
      ∀ V, jet (g z.1) (F z.1) (p.N z.1) k z.2 V =
        A z.1 z.2 (fun i => differential (F z.1) z.2 (V i))) :
    J k v ∘ p.lift =ᶠ[𝓝 (p.t,p.x)] fun z => A z.1 z.2
      (fun i => slide p.normal (p.N z.1 z.2) (p.push (v i))) := by
  rw [nhdsWithin_eq_nhds.mpr p.interior] at he
  have hd : 1 + ⟪p.normal,p.normal⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq,p.unit.1]; norm_num
  have hc : ContinuousAt (fun z : ℝ × M => 1 + ⟪p.normal,p.N z.1 z.2⟫_ℝ) (p.t,p.x) :=
    continuousAt_const.add (continuousAt_const.inner p.normalAt.continuousAt)
  have h := p.hn.2
  rw [nhdsWithin_eq_nhds.mpr p.interior] at h
  filter_upwards [p.lift_near hf hg hy,he,h,hc.eventually_ne hd,p.interior] with z hz ha hn hd' hi
  rw [Function.comp_apply,hz.2.2.2.2,ha.2]
  simp only [Function.comp_apply,p.moved_push hf hg hi.1 hn hd']

end Lift

section Curves
variable {X : Type}

def curveDirection (c : X → ℝ → X) (t : X → ℝ) (h : ∀ p, c p (t p) = p) : Direction X where
  D a b := ∀ p, HasDerivAt (a ∘ c p) (b p) (t p)
  unique ha hb := funext fun p => (ha p).unique (hb p)
  zero p := hasDerivAt_const _ (0:ℝ)
  add ha hb p := (ha p).add (hb p)
  sub ha hb p := (ha p).sub (hb p)
  scale s := fun {_ _} ha p => (ha p).const_mul s
  mul ha hb p := by
    have he := (ha p).mul (hb p)
    simp only [Function.comp_apply,h] at he
    exact he

variable {s : ℝ} {k : ℕ}

lemma slide_deriv {n : ℝ → Ambient m} {z : Ambient m}
    (hn : DifferentiableAt ℝ n s) (hz : ⟪z,n s⟫_ℝ = 0) (hu : ‖n s‖ = 1) :
    ∃ c : ℝ, HasDerivAt (fun r => slide (n s) (n r) z) (c • n s) s := by
  have hd : 1 + ⟪n s,n s⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  let b := fun r => ⟪z,n r⟫_ℝ / (1 + ⟪n s,n r⟫_ℝ)
  have hb : DifferentiableAt ℝ b s := ((differentiableAt_const _).inner ℝ hn).div
    ((differentiableAt_const _).add ((differentiableAt_const _).inner ℝ hn)) hd
  have h := (hasDerivAt_const s z).sub
    (hb.hasDerivAt.smul ((hasDerivAt_const s (n s)).add hn.hasDerivAt))
  have h0 : b s = 0 := by simp [b,hz]
  refine ⟨-(deriv b s + deriv b s),?_⟩
  convert h using 1
  · rfl
  simp only [Pi.add_apply,h0,zero_smul,zero_add,add_zero,zero_sub,neg_smul,add_smul,smul_add]

lemma eval_normal_deriv {A : ℝ → Arr m k} {V : Fin k → ℝ → Ambient m}
    {n : Ambient m} (hu : ‖n‖ = 1) (ha : DifferentiableAt ℝ A s)
    (ht : Tangential n (A s))
    (hv : ∀ i, ∃ c : ℝ, HasDerivAt (V i) (c • n) s) :
    HasDerivAt (fun r => A r (fun i => V i r)) ((deriv A s) (fun i => V i s)) s := by
  choose c hc using hv
  have he := (ha.hasDerivAt.hasFDerivAt.continuousMultilinearMap_apply
    (g := V) (fun i => (hc i).hasFDerivAt)).hasDerivAt
  have hz (i : Fin k) : A s (Function.update (fun j => V j s) i (c i • n)) = 0 := by
    rw [← ht]
    apply (A s).map_coord_zero i
    rw [Function.update_self,map_smul,proj_self hu,smul_zero]
  convert he using 1
  simp only [add_apply,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one]
  change _ = _ + ∑ i, A s (Function.update (fun j => V j s) i (c i • n))
  simp only [hz,Finset.sum_const_zero,add_zero]
  rfl
end Curves

section Time
variable (p : Point F T g)
local notation "J" => componentsAt F T g

def Point.timePath (s : ℝ) := p.lift (s,p.x)

def temporalDirection (F : ℝ → M → Ambient m) (T : ℝ) (g : ℝ → RiemannianMetric M) :=
  curveDirection (X := Point F T g) Point.timePath Point.t (fun p => p.lift_self)

def timeJet (F : ℝ → M → Ambient m) (T : ℝ) (g : ℝ → RiemannianMetric M) :
    Fields m (Point F T g) := fun k v p => deriv (componentsAt F T g k v ∘ p.timePath) p.t

lemma Point.time_tendsto : Tendsto (fun s => (s,p.x)) (𝓝 p.t) (𝓝 (p.t,p.x)) :=
  (continuous_id.prodMk continuous_const).continuousAt

lemma Point.time_reg {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {A : ℝ → M → B} (ha : Reg (Ico 0 T) p.t p.x A) :
    DifferentiableAt ℝ (fun s => A s p.x) p.t := by
  have hi : ContMDiffAt 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod M.model) ∞
      (fun s : ℝ => (s,p.x)) p.t := contMDiffAt_id.prodMk contMDiffAt_const
  exact (contMDiffAt_iff_contDiffAt.mp
    ((ha.contMDiffAt p.interior).comp (f := fun s => (s,p.x)) p.t hi)).differentiableAt (by simp)

lemma timeJet_deriv (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (k : ℕ) (v : Components m k)
    {A : ℝ → M → Arr m (2+k)} (ha : Reg (Ico 0 T) p.t p.x A)
    (he : ∀ᶠ z in 𝓝[Ico 0 T ×ˢ univ] (p.t,p.x), Tangential (p.N z.1 z.2) (A z.1 z.2) ∧
      ∀ V, jet (g z.1) (F z.1) (p.N z.1) k z.2 V =
        A z.1 z.2 (fun i => differential (F z.1) z.2 (V i))) :
    HasDerivAt (J k v ∘ p.timePath)
      ((deriv (fun s => A s p.x) p.t) (p.push ∘ v)) p.t := by
  let V := fun i s => slide p.normal (p.N s p.x) (p.push (v i))
  have hv (i) : ∃ c : ℝ, HasDerivAt (V i) (c • p.normal) p.t :=
    slide_deriv (p.time_reg (A := p.N) p.hn.1) (p.unit.2 _) p.unit.1
  have h := eval_normal_deriv p.unit.1 (p.time_reg ha)
    (he.self_of_nhdsWithin ⟨p.mem,trivial⟩).1 hv
  have h0 : (fun i => V i p.t) = p.push ∘ v := funext fun _ => p.slide_self _
  rw [h0] at h
  exact h.congr_of_eventuallyEq (p.time_tendsto.eventually (p.component_near hf hg hy k v he))

lemma temporalJet (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (k : ℕ) (v : Components m k) :
    (temporalDirection F T g).D (J k v) (timeJet F T g k v) := by
  intro q
  obtain ⟨A,ha,he⟩ := jetRep hf.2 q.mem hg q.hn k
  exact (timeJet_deriv q hf hg hy k v ha he).differentiableAt.hasDerivAt

lemma temporalScalar (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (k : ℕ) (u : Point F T g → ℝ)
    (h : (temporalDirection F T g).D (fun q => y k q.t q.x) u) :
    HasDerivAt (fun s => y k s p.x) (u p) p.t := by
  apply (h p).congr_of_eventuallyEq
  filter_upwards [p.time_tendsto.eventually (p.lift_near hf hg hy)] with s hs
  change y k s p.x = y k (p.lift (s,p.x)).t (p.lift (s,p.x)).x
  rw [hs.1,hs.2.1]

end Time

section Spatial
open private pt invSmooth center from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
variable {x : M}

def coordCurve (x : M) (v : Tangent M x) (r : ℝ) :=
  (extChartAt M.model x).symm (pt x + r • components x x v)

@[simp] lemma coordCurve_zero (v : Tangent M x) : coordCurve x v 0 = x := by
  rw [coordCurve,zero_smul,add_zero]
  exact center x

lemma coordCurve_tendsto (hb : M.model.boundary M = ∅) (v : Tangent M x) :
    Tendsto (coordCurve x v) (𝓝 0) (𝓝 x) := by
  have h : ContinuousAt (fun r : ℝ => pt x + r • components x x v) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have he : Tendsto (fun r : ℝ => pt x + r • components x x v) (𝓝 0) (𝓝 (pt x)) := by
    simpa only [ContinuousAt,zero_smul,add_zero] using h
  have hi := (invSmooth hb x).continuousAt
  unfold ContinuousAt at hi
  rw [show (extChartAt M.model x).symm (pt x) = x from center x] at hi
  exact hi.comp he

lemma coordCurve_deriv {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hb : M.model.boundary M = ∅) {a : M → B}
    (ha : MDifferentiableAt M.model 𝓘(ℝ,B) a x) (v : Tangent M x) :
    HasDerivAt (a ∘ coordCurve x v) (show B from mfderiv M.model 𝓘(ℝ,B) a x v) 0 := by
  have h := repDiff hb ha
  let b := fun r : ℝ => pt x + r • components x x v
  have h0 : b 0 = pt x := by simp [b]
  have hd : HasDerivAt b (components x x v) 0 := by
    simpa only [zero_add,one_smul] using! (hasDerivAt_const (0:ℝ) (pt x)).add
      ((hasDerivAt_id' (0:ℝ)).smul_const (components x x v))
  have ht : DifferentiableAt ℝ (localRep x a) (b 0) := h0.symm ▸ h
  have he := ht.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  rw [h0,repDeriv h] at he
  exact he

variable (p : Point F T g) (i : Fin (m+1))
def Point.spacePath (r : ℝ) := p.lift (p.t,coordCurve p.x (p.e i) r)

def spatialDirection (F : ℝ → M → Ambient m) (T : ℝ) (g : ℝ → RiemannianMetric M)
    (i : Fin (m+1)) :=
  curveDirection (X := Point F T g) (fun q => q.spacePath i) (fun _ => 0)
    (by intro q; simp [Point.spacePath])

lemma Point.space_tendsto (hf : closedMCF (Ico 0 T) F) :
    Tendsto (fun r => (p.t,coordCurve p.x (p.e i) r)) (𝓝 0) (𝓝 (p.t,p.x)) :=
  tendsto_const_nhds.prodMk_nhds (coordCurve_tendsto hf.1.2 _)

end Spatial

section Shift
open private sliceRep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
local notation "J" => componentsAt F T g

lemma spatialShift (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (i : Fin (m+1)) :
    Shifts (spatialDirection F T g i) J i := by
  intro k v p
  obtain ⟨A,ha,he⟩ := jetRep hf.2 p.mem hg p.hn k
  obtain ⟨D,_,hD⟩ := ambientDerivative hf.2 p.mem p.hn ha
  obtain ⟨_,_,hN⟩ := ambientDerivative hf.2 p.mem p.hn (A := p.N) p.hn.1
  have ht := (he.self_of_nhdsWithin ⟨p.mem,trivial⟩).1
  have hnear := (nearSlice he).self_of_nhdsWithin ⟨p.mem,trivial⟩
  have hD' := hD.self_of_nhdsWithin ⟨p.mem,trivial⟩
  let b := coordCurve p.x (p.e i)
  let V := fun j r => slide p.normal (p.N p.t (b r)) (p.push (v j))
  have hn : DifferentiableAt ℝ (fun r => p.N p.t (b r)) 0 :=
    (coordCurve_deriv hf.1.2 (hN.self_of_nhdsWithin ⟨p.mem,trivial⟩).1 (p.e i)).differentiableAt
  have h0 : p.N p.t (b 0) = p.normal := by simp [b,Point.normal]
  have hv (j) : ∃ c : ℝ, HasDerivAt (V j) (c • p.normal) 0 := by
    have h := slide_deriv (z := p.push (v j)) hn (by rw [h0]; exact p.unit.2 _)
      (by rw [h0]; exact p.unit.1)
    rw [h0] at h
    exact h
  have hd := coordCurve_deriv hf.1.2 hD'.1 (p.e i)
  have hd' := eval_normal_deriv p.unit.1 hd.differentiableAt
    (by rw [Function.comp_apply,coordCurve_zero]; exact ht) hv
  have e : (fun j => V j 0) = p.push ∘ v := by
    funext j
    unfold V
    rw [h0,p.slide_self]
    rfl
  rw [e,hd.deriv] at hd'
  have hh := covRep (hf.2.2.2.2 p.t p.mem).1 (sliceRep hf.2 p.mem p.x) (hg p.t p.mem)
    p.unit hD'.1 ht (a := jet (g p.t) (F p.t) (p.N p.t) k)
    (hnear.mono fun _ h => h.2) _ hD'.2.2 (p.e ∘ prepend i v)
  change HasDerivAt (J k v ∘ p.spacePath i)
    (jet (g p.t) (F p.t) (p.N p.t) (k+1) p.x (p.e ∘ prepend i v)) 0
  rw [jet,hh]
  change HasDerivAt _ ((D p.t p.x (proj p.normal (p.push i)))
    (fun j => proj p.normal (p.push (v j)))) 0
  simp only [Point.push,proj_push p.unit,hD'.2.2]
  exact hd'.congr_of_eventuallyEq ((p.space_tendsto i hf).eventually
    (p.component_near hf hg hy k v he))

end Shift

section Scalar
open Transport.Native
open private sliceRep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
variable {x : M} {G : RiemannianMetric M}

lemma hessianFormula {a : M → ℝ} (ha : ScalarOn M univ a) (u v : Tangent M x) :
    G.g x (leviCivita G (gradient G a) x u) v =
      d (fun z => d a z (extend x v z)) x u - d a x (leviCivita G (extend x v) x u) := by
  let α : TensorCalculus.OneForm M := fun z =>
    (mfderiv M.model 𝓘(ℝ,ℝ) a z).toLinearMap
  have hα : CovectorFieldOn M (extChartAt M.model x).source α := by
    intro U ho _ V hV
    exact directional_smooth ho (ha.mono (subset_univ U)) hV
  have h := TensorCalculus.covectorD_eval G (isOpen_extChartAt_source x)
    (mem_extChartAt_source x) hα (extend_smooth x u) (extend_smooth x v)
  unfold TensorCalculus.covectorD TensorCalculus.dualD nabla at h
  simp only [extend_self] at h
  exact h

lemma ambientHessian {a : M → ℝ} (ha : ScalarOn M univ a) {f : M → Ambient m}
    (hf : hypersurface f) (hf' : ContDiffAt ℝ 2 (MeanJetRegularity.localRep x f)
      (extChartAt M.model x x))
    (hg : ∀ z u v, G.g z u v = ⟪differential f z u,differential f z v⟫_ℝ)
    {n : Ambient m} (hn : unitNormal f x n)
    {B : M → Ambient m →L[ℝ] ℝ}
    (hb : MDifferentiableAt M.model 𝓘(ℝ,Ambient m →L[ℝ] ℝ) B x)
    (hb0 : B x n = 0)
    (he : ∀ᶠ z in 𝓝 x, ∀ w, B z (differential f z w) = d a z w)
    (u v : Tangent M x) :
    G.g x (leviCivita G (gradient G a) x u) v =
      (show Ambient m →L[ℝ] ℝ from mfderiv M.model 𝓘(ℝ,Ambient m →L[ℝ] ℝ) B x u)
        (differential f x v) := by
  let b := fun z => differential f z (extend x v z)
  have h := (coordCurve_deriv hf.2.1 hb u).clm_apply
    (coordCurve_deriv hf.2.1 (pushDiff hf' v).1 u)
  have hs := directional_smooth (isOpen_extChartAt_source x) (ha.mono (subset_univ _))
    (extend_smooth x v)
  have hd := coordCurve_deriv hf.2.1 ((hs.contMDiffAt
    ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))).mdifferentiableAt (by simp)) u
  have heq : (fun r => B (coordCurve x u r) (b (coordCurve x u r))) =ᶠ[𝓝 0]
      (fun z => d a z (extend x v z)) ∘ coordCurve x u := by
    filter_upwards [(coordCurve_tendsto hf.2.1 u).eventually he] with r hr
    exact hr _
  have hq := (hd.congr_of_eventuallyEq heq).unique h
  change d (fun z => d a z (extend x v z)) x u =
    (show Ambient m →L[ℝ] ℝ from mfderiv M.model 𝓘(ℝ,Ambient m →L[ℝ] ℝ) B x u)
      (b (coordCurve x u 0)) + B (coordCurve x u 0) (differential b x u) at hq
  rw [coordCurve_zero,show b x = differential f x v by simp [b,extend_self],
    show differential b x u = acceleration f x u v from (pushDiff hf' v).2 u,
    gaussAcceleration hf hf' hg hn,map_add,map_smul,hb0,smul_zero,add_zero,
    he.self_of_nhds] at hq
  rw [hessianFormula ha,hq,add_sub_cancel_right]

lemma spatialScalar (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) {a : ℝ → M → ℝ} (ha : ∀ t ∈ Ioo 0 T, ScalarOn M univ (a t))
    (i : Fin (m+1)) :
    (spatialDirection F T g i).D (fun p => a p.t p.x) (fun p => d (a p.t) p.x (p.e i)) := by
  intro p
  have hs := ((ha _ p.ht).contMDiffAt (univ_mem : univ ∈ 𝓝 p.x)).mdifferentiableAt (by simp)
  apply (coordCurve_deriv hf.1.2 hs (p.e i)).congr_of_eventuallyEq
  filter_upwards [(p.space_tendsto i hf).eventually (p.lift_near hf hg hy)] with r hr
  change a (p.lift _).t (p.lift _).x = _
  rw [hr.1,hr.2.1]
  rfl

theorem scalarTrace (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y)
    (k : ℕ) (L : Fin (m+1) → Point F T g → ℝ)
    (hl : ∀ i, twice (spatialDirection F T g i) (fun q => y k q.t q.x) (L i))
    (p : Point F T g) : (∑ i, L i) p = laplacian (g p.t) (y k p.t) p.x := by
  have ha := (regularity hf hp hg hy).2 k
  obtain ⟨B,hB,hb⟩ := ambientDerivative hf.2 p.mem p.hn (energyReg hf.2 p.mem hg y hy k p.x)
  obtain ⟨_,_,hB'⟩ := ambientDerivative hf.2 p.mem p.hn hB
  obtain ⟨_,_,hN⟩ := ambientDerivative hf.2 p.mem p.hn (A := p.N) p.hn.1
  have hd := (hB'.self_of_nhdsWithin ⟨p.mem,trivial⟩).1
  have h0 := (hb.self_of_nhdsWithin ⟨p.mem,trivial⟩).2.1
  have he := (nearSlice hb).self_of_nhdsWithin ⟨p.mem,trivial⟩
  let C : Tangent M p.x →ₗ[ℝ] Ambient m →L[ℝ] ℝ :=
    (mfderiv M.model 𝓘(ℝ,Ambient m →L[ℝ] ℝ) (B p.t) p.x).toLinearMap
  let P : Tangent M p.x →ₗ[ℝ] Ambient m := (mfderiv M.model 𝓘(ℝ,Ambient m) (F p.t) p.x).toLinearMap
  have hess (u v : Tangent M p.x) :
      (g p.t).g p.x (leviCivita (g p.t) (gradient (g p.t) (y k p.t)) p.x u) v =
      C u (P v) :=
    ambientHessian (ha p.t p.ht) (hf.2.2.2.2 p.t p.mem).1 (sliceRep hf.2 p.mem p.x)
      (hg p.t p.mem) p.unit hd h0 (he.mono fun _ h => h.2.2) u v
  unfold laplacian divergence
  simp only [hess]
  have htrace := p.he.trace (fun u v => C u (P v))
    (fun v => ⟨(ContinuousLinearMap.apply ℝ ℝ (P v)).toLinearMap.comp C,fun _ => rfl⟩)
    (fun u => ⟨(C u).toLinearMap.comp P,fun _ => rfl⟩)
  rw [htrace,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a,ha',hl'⟩ := hl i
  rw [(spatialDirection F T g i).unique ha' (spatialScalar hf hg hy ha i)] at hl'
  let b := coordCurve p.x (p.e i)
  have hn : DifferentiableAt ℝ (fun r => p.N p.t (b r)) 0 :=
    (coordCurve_deriv hf.1.2 (hN.self_of_nhdsWithin ⟨p.mem,trivial⟩).1 (p.e i)).differentiableAt
  have hn0 : p.N p.t (b 0) = p.normal := by simp [b,Point.normal]
  obtain ⟨c,hc⟩ := slide_deriv (z := p.push i) hn (by rw [hn0]; exact p.unit.2 _)
    (by rw [hn0]; exact p.unit.1)
  rw [hn0] at hc
  have hh := (coordCurve_deriv hf.1.2 hd (p.e i)).clm_apply hc
  change HasDerivAt (fun r => B p.t (b r) (slide p.normal (p.N p.t (b r)) (p.push i)))
    (C (p.e i) (slide p.normal (p.N p.t (b 0)) (p.push i)) +
      B p.t (b 0) (c • p.normal)) 0 at hh
  have hb0 : b 0 = p.x := coordCurve_zero _
  rw [hn0,p.slide_self,hb0,map_smul,show B p.t p.x p.normal = 0 from h0,smul_zero,add_zero] at hh
  apply (hl' p).unique
  apply hh.congr_of_eventuallyEq
  rw [nhdsWithin_eq_nhds.mpr p.interior] at hb
  filter_upwards [(p.space_tendsto i hf).eventually (p.lift_near hf hg hy),
    (p.space_tendsto i hf).eventually hb] with r hr hbr
  let q := p.spacePath i r
  have ht : q.t = p.t := hr.1
  have hx : q.x = b r := hr.2.1
  have hq : q.push i = slide p.normal (p.N p.t (b r)) (p.push i) := hr.2.2.2.1 i
  change d (y k q.t) q.x (q.e i) = B p.t (b r) _
  rw [← hq,← hx,← ht]
  have hbr' : ∀ w, B q.t q.x (differential (F q.t) q.x w) = d (y k q.t) q.x w := by
    rw [ht,hx]
    exact hbr.2.2
  exact (hbr' _).symm

end Scalar

section Affine
open private diffTime pairConst mixed smoothRep rep pt center meanEq meanPair
  sliceRep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
variable (p : Point F T g)

def Point.speed (v : Tangent M p.x) :=
  scalarMean (F p.t) p.x p.normal • shape (g p.t) (F p.t) p.normal v

def Point.linearFrame (s : ℝ) (i : Fin (m+1)) :=
  p.e i + (s-p.t) • p.speed (p.e i)

lemma Point.linearFrame_at : p.linearFrame p.t = p.e := by
  funext i
  simp [Point.linearFrame]

lemma Point.linearFrame_parallel : AlongTime p p.linearFrame := by
  refine ⟨p.linearFrame_at,fun i => ?_⟩
  rw [p.linearFrame_at]
  let : NormedAddCommGroup (Tangent M p.x) := inferInstanceAs (NormedAddCommGroup (Model M))
  let : NormedSpace ℝ (Tangent M p.x) := inferInstanceAs (NormedSpace ℝ (Model M))
  have h := (hasDerivAt_const p.t (p.e i)).add
    (((hasDerivAt_id' p.t).sub_const p.t).smul_const (p.speed (p.e i)))
  rw [zero_add,one_smul] at h
  exact h

lemma meanDerivativePair (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (u v : Tangent M p.x) :
    ⟪differential (F p.t) p.x v, fderiv ℝ (rep (meanVector (F p.t)) p.x)
      (pt p.x) (components p.x p.x u) + differential (F p.t) p.x (p.speed u)⟫_ℝ = 0 := by
  let V := rep (meanVector (F p.t)) p.x
  let W := fun z => differential (F p.t) z (extend p.x v z)
  have hs := (hf.2.2.2.2 p.t p.mem).1
  have hV := (mixed hf.2.1 hf.2.2.1 p.mem (smoothRep hf.2 p.mem p.x) V
    (fun z => hp _ p.mem ((extChartAt M.model p.x).symm z))).1
  have hW := pushDiff (sliceRep hf.2 p.mem p.x) v
  have he : ∀ᶠ z in 𝓝 (pt p.x), ⟪localRep p.x W z,V z⟫_ℝ = 0 :=
    Eventually.of_forall fun _ => meanPair _ _ _
  have hd := repDiff hs.2.1 hW.1
  have h := pairConst hd (hV.differentiableAt (by simp)) he (components p.x p.x u)
  have hv : V (pt p.x) = scalarMean (F p.t) p.x p.normal • p.normal := by
    unfold V rep
    rw [Function.comp_apply,show (extChartAt M.model p.x).symm (pt p.x) = p.x from center p.x]
    exact meanEq hf.2 hp p.mem p.unit
  have h0 : localRep p.x W (pt p.x) = differential (F p.t) p.x v := by
    rw [repVal]
    simp [W,Transport.Native.extend_self]
  rw [h0,hv,real_inner_smul_right,repDeriv hd] at h
  change ⟪differential (F p.t) p.x v, fderiv ℝ V (pt p.x) (components p.x p.x u)⟫_ℝ +
    scalarMean (F p.t) p.x p.normal * flowSecondForm (F p.t) p.x p.normal u v = 0 at h
  rw [inner_add_right,← hg p.t p.mem,Point.speed,map_smul,smul_eq_mul,shape,formSharp,
    formSymm hf p.mem p.normal v u]
  exact h

lemma affinePush (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (i : Fin (m+1)) :
    ∃ c : ℝ, HasDerivAt (fun s => differential (F s) p.x (p.linearFrame s i)) (c • p.normal) p.t := by
  have h (v : Tangent M p.x) := (diffTime hf.2 hp p.mem p.x v).hasDerivAt
    (Ico_mem_nhds p.ht.1 p.ht.2)
  have hd := (h (p.e i)).add (((hasDerivAt_id' p.t).sub_const p.t).smul (h (p.speed (p.e i))))
  simp only [sub_self,zero_smul,zero_add,one_smul] at hd
  rw [parallelNormal (hf.2.2.2.2 p.t p.mem).1 p.unit _ (meanDerivativePair p hf hp hg (p.e i))] at hd
  refine ⟨_,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards with s
  let L : Tangent M p.x →ₗ[ℝ] Ambient m :=
    (mfderiv M.model 𝓘(ℝ,Ambient m) (F s) p.x).toLinearMap
  change L (p.e i + (s-p.t) • p.speed (p.e i)) = L (p.e i) + (s-p.t) • L (p.speed (p.e i))
  rw [map_add,map_smul]

theorem affineComponents (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (k : ℕ) (v : Components m k) :
    HasDerivAt (timeComponent p p.linearFrame k v) (timeJet F T g k v p) p.t := by
  obtain ⟨A,ha,he⟩ := jetRep hf.2 p.mem hg p.hn k
  have h := timeJet_deriv p hf hg hy k v ha he
  let V := fun j s => differential (F s) p.x (p.linearFrame s (v j))
  have hv (j) : ∃ c : ℝ, HasDerivAt (V j) (c • p.normal) p.t := affinePush p hf hp hg _
  have hd := eval_normal_deriv p.unit.1 (p.time_reg ha)
    (he.self_of_nhdsWithin ⟨p.mem,trivial⟩).1 hv
  have h0 : (fun j => V j p.t) = p.push ∘ v := by
    simp only [V,p.linearFrame_at]
    rfl
  rw [h0,← h.deriv] at hd
  apply hd.congr_of_eventuallyEq
  rw [nhdsWithin_eq_nhds.mpr p.interior] at he
  filter_upwards [p.time_tendsto.eventually he] with s hs
  exact hs.2 (p.linearFrame s ∘ v)

end Affine

section Brackets
local notation "J" => componentsAt F T g
local notation "W" => timeJet F T g

theorem cubicOfBrackets (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (hev : Evolution F (Ico 0 T) g)
    (hs : ∀ k i j v, swap J k i j v = rotate J k v (gaussRotation J i j))
    (ht : ∀ k i v, (spatialDirection F T g i).D (W k v)
      (W (k+1) (prepend i v) - timeError J k i v)) : Cubic T g y := by
  exact cubicOfTransport hf hp hg hy hev _ _ _ (spatialShift hf hg hy) (temporalJet hf hg hy)
    (fun p => ⟨_,p.linearFrame_parallel,affineComponents p hf hp hg hy 0⟩) hs ht
    (fun k u h p => temporalScalar p hf hg hy k u h) (scalarTrace hf hp hg hy)
end Brackets

section RotationCalculus
variable {k : ℕ} {s : ℝ} {n : ℝ → Ambient m} {n' : Ambient m}

lemma slide_velocity (hu' : ∀ᶠ r in 𝓝 s, ‖n r‖ = 1) (hn : HasDerivAt n n' s) (hu : ‖n s‖ = 1) (z : Ambient m)
    (hz : ⟪z,n s⟫_ℝ = 0) :
    HasDerivAt (fun r => slide (n s) (n r) z) ((-⟪n',z⟫_ℝ) • n s) s := by
  obtain ⟨c,hc⟩ := slide_deriv hn.differentiableAt hz hu
  have h := (hn.inner ℝ hc)
  have h0 : slide (n s) (n s) z = z := by rw [slide,hz,zero_div,zero_smul,sub_zero]
  have hd : 1 + ⟪n s,n s⟫_ℝ ≠ 0 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have he : (fun r => ⟪n r,slide (n s) (n r) z⟫_ℝ) =ᶠ[𝓝 s] fun _ => 0 := by
    have hcont : ContinuousAt (fun r => 1 + ⟪n s,n r⟫_ℝ) s :=
      continuousAt_const.add (continuousAt_const.inner hn.continuousAt)
    filter_upwards [hcont.eventually_ne hd,hu'] with r hr hr'
    rw [real_inner_comm]
    exact slide_perp hr' hr z
  have hq := h.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq he)
  rw [h0,real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at hq
  rwa [show -⟪n',z⟫_ℝ = c by linarith]

lemma eval_deriv {A : ℝ → Arr m k} {A' : Arr m k} {V : Fin k → ℝ → Ambient m}
    {c : Fin k → ℝ} (ha : HasDerivAt A A' s)
    (hv : ∀ i, HasDerivAt (V i) (c i • n s) s) :
    HasDerivAt (fun r => A r (fun i => V i r))
      (A' (fun i => V i s) + ∑ i, c i * A s (Function.update (fun j => V j s) i (n s))) s := by
  have h := (ha.hasFDerivAt.continuousMultilinearMap_apply
    (g := V) (fun i => (hv i).hasFDerivAt)).hasDerivAt
  convert h using 1
  simp only [add_apply,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one,map_smul,smul_eq_mul]
  rfl

lemma normalSlot {A : Arr m k} {z : Ambient m} (ha : Tangential z A) (hu : ‖z‖ = 1)
    (V : Fin k → Ambient m) (l : Fin k) : A (Function.update V l z) = 0 := by
  rw [← ha]
  apply A.map_coord_zero l
  rw [Function.update_self,proj_self hu]

lemma normalSlot_deriv {A : ℝ → Arr m k} {A' : Arr m k}
    (ha : HasDerivAt A A' s) (hn : HasDerivAt n n' s)
    (ht : ∀ᶠ r in 𝓝 s, Tangential (n r) (A r) ∧ ‖n r‖ = 1)
    (V : Fin k → Ambient m) (l : Fin k) :
    A' (Function.update V l (n s)) = -A s (Function.update V l n') := by
  let U := Function.update (fun j => fun _ : ℝ => V j) l n
  let W := Function.update (fun _ : Fin k => (0 : Ambient m)) l n'
  have hv (i : Fin k) : HasDerivAt (U i) (W i) s := by
    by_cases h : i = l
    · subst i; simpa only [U,W,Function.update_self] using hn
    simp only [U,W,Function.update_of_ne h]
    exact hasDerivAt_const s _
  have hd := (ha.hasFDerivAt.continuousMultilinearMap_apply
    (g := U) (fun i => (hv i).hasFDerivAt)).hasDerivAt
  have he (r : ℝ) : (fun i => U i r) = Function.update V l (n r) := by
    funext i
    by_cases h : i = l
    · subst i; simp [U]
    simp [U,h]
  have e : (fun r => A r (fun i => U i r)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [ht] with r hr
    rw [he]
    exact normalSlot hr.1 hr.2 V l
  have h := hd.unique ((hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq e)
  simp only [add_apply,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply_one,he] at h
  rw [Finset.sum_eq_single l] at h
  · simp only [W,Function.update_self] at h
    change A' (Function.update V l (n s)) +
      A s (Function.update (Function.update V l (n s)) l n') = 0 at h
    rw [Function.update_idem] at h
    exact eq_neg_of_add_eq_zero_left h
  · intro i _ hi
    simp only [W,Function.update_of_ne hi,map_zero]
  · simp

end RotationCalculus

section Spacetime
open private sliceRep pt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
variable (p : Point F T g) {k : ℕ}
local notation "J" => componentsAt F T g

def Point.line (i : Fin (m+1)) (r : ℝ) := (p.t,coordCurve p.x (p.e i) r)
@[simp] lemma Point.line_zero (i : Fin (m+1)) : p.line i 0 = (p.t,p.x) := by
  simp [Point.line]

def Point.vel (i : Fin (m+1)) := differential (p.N p.t) p.x (p.e i)

lemma Point.normal_velocity (hf : closedMCF (Ico 0 T) F) (i : Fin (m+1)) :
    HasDerivAt (Function.uncurry p.N ∘ p.line i) (p.vel i) 0 ∧
    ∀ j, -⟪p.vel i,p.push j⟫_ℝ = II J i j p := by
  obtain ⟨_,_,hN⟩ := ambientDerivative hf.2 p.mem p.hn (A := p.N) p.hn.1
  have h := (hN.self_of_nhdsWithin ⟨p.mem,trivial⟩).1
  refine ⟨coordCurve_deriv hf.1.2 h (p.e i),fun j => ?_⟩
  exact formNormal (hf.2.2.2.2 p.t p.mem).1 (sliceRep hf.2 p.mem p.x)
    ((nearSlice p.hn.2).self_of_nhdsWithin ⟨p.mem,trivial⟩) h (p.e i) (p.e j)

def Point.moving (z : ℝ × M) (j : Fin (m+1)) :=
  slide p.normal (p.N z.1 z.2) (p.push j)

lemma Point.moving_velocity (hf : closedMCF (Ico 0 T) F) (i j : Fin (m+1)) :
    HasDerivAt (fun r => p.moving (p.line i r) j) (II J i j p • p.normal) 0 := by
  obtain ⟨hn,he⟩ := p.normal_velocity hf i
  have h := p.hn.2
  rw [nhdsWithin_eq_nhds.mpr p.interior] at h
  have hu : ∀ᶠ r in 𝓝 0, ‖(Function.uncurry p.N ∘ p.line i) r‖ = 1 :=
    ((p.space_tendsto i hf).eventually h).mono fun _ hz => hz.1
  have h0 : (Function.uncurry p.N ∘ p.line i) 0 = p.normal := by rw [Function.comp_apply,p.line_zero]; rfl
  have hd := slide_velocity hu hn (by rw [h0]; exact p.unit.1) (p.push j)
    (by rw [h0]; exact p.unit.2 _)
  rw [h0,he] at hd
  exact hd

lemma Point.slotExpand (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    {A : Arr m (2+k)} (ht : Tangential p.normal A)
    (he : ∀ v, J k v p = A (p.push ∘ v))
    (v : Components m k) (l : Fin (2+k)) (z : Ambient m) :
    -A (Function.update (p.push ∘ v) l z) =
      ∑ b, -⟪z,p.push b⟫_ℝ * J k (Function.update v l b) p := by
  let L := A.toContinuousLinearMap (p.push ∘ v) l
  let w := (InnerProductSpace.toDual ℝ (Ambient m)).symm L
  have hw (a : Ambient m) : ⟪w,a⟫_ℝ = L a := InnerProductSpace.toDual_symm_apply
  have h := p.he.ambient (hf.2.2.2.2 p.t p.mem).1 (hg p.t p.mem p.x) p.unit z w
    ((hw _).trans (normalSlot ht p.unit.1 _ _))
  rw [real_inner_comm w z,hw] at h
  change -L z = _
  rw [← h,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  rw [hw,neg_mul,he,Function.comp_update]
  rfl

structure JetData (p : Point F T g) (k : ℕ) where
  A : ℝ → M → Arr m (2+k)
  D : ℝ → M → Ambient m →L[ℝ] Arr m (2+k)
  ra : Reg (Ico 0 T) p.t p.x A
  rd : Reg (Ico 0 T) p.t p.x D
  rep : ∀ᶠ z in 𝓝[Ico 0 T ×ˢ univ] (p.t,p.x), Tangential (p.N z.1 z.2) (A z.1 z.2) ∧
    ∀ V, jet (g z.1) (F z.1) (p.N z.1) k z.2 V =
      A z.1 z.2 (fun i => differential (F z.1) z.2 (V i))
  deriv : ∀ᶠ z in 𝓝[Ico 0 T ×ˢ univ] (p.t,p.x),
    MDifferentiableAt M.model 𝓘(ℝ,Arr m (2+k)) (A z.1) z.2 ∧
      D z.1 z.2 (p.N z.1 z.2) = 0 ∧ ∀ v : Tangent M z.2,
        D z.1 z.2 (differential (F z.1) z.2 v) =
          mfderiv M.model 𝓘(ℝ,Arr m (2+k)) (A z.1) z.2 v

lemma jetDataExists (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (k : ℕ) : Nonempty (JetData p k) := by
  obtain ⟨A,ha,he⟩ := jetRep hf.2 p.mem hg p.hn k
  obtain ⟨D,hd,hd'⟩ := ambientDerivative hf.2 p.mem p.hn ha
  exact ⟨A,D,ha,hd,he,hd'⟩

namespace JetData
variable {p} (b : JetData p k)
def a := b.A p.t p.x
def B := b.D p.t p.x
lemma tan : Tangential p.normal b.a := (b.rep.self_of_nhdsWithin ⟨p.mem,trivial⟩).1
lemma val (v : Components m k) : J k v p = b.a (p.push ∘ v) :=
  (b.rep.self_of_nhdsWithin ⟨p.mem,trivial⟩).2 _
lemma zero : b.B p.normal = 0 := (b.deriv.self_of_nhdsWithin ⟨p.mem,trivial⟩).2.1

lemma next (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (j : Fin (m+1)) (v : Components m k) :
    (J (k+1) (prepend j v) ∘ p.lift) =ᶠ[𝓝 (p.t,p.x)] fun z =>
      b.D z.1 z.2 (p.moving z j) (p.moving z ∘ v) := by
  have he : ∀ᶠ z in 𝓝[Ico 0 T ×ˢ univ] (p.t,p.x),
      Tangential (p.N z.1 z.2)
        (restrictArr (p.N z.1 z.2) (nextArr (b.D z.1 z.2))) ∧
      ∀ V, jet (g z.1) (F z.1) (p.N z.1) (k+1) z.2 V =
        restrictArr (p.N z.1 z.2) (nextArr (b.D z.1 z.2))
          (fun i => differential (F z.1) z.2 (V i)) := by
    filter_upwards [b.rep,nearSlice b.rep,b.deriv,p.hn.2,self_mem_nhdsWithin]
      with z ha hnear hd hn hm
    refine ⟨tangential hn.1 _,fun V => ?_⟩
    rw [jet]
    exact covRep (hf.2.2.2.2 z.1 hm.1).1 (sliceRep hf.2 hm.1 z.2) (hg z.1 hm.1)
      hn hd.1 ha.1 (hnear.mono fun _ h => h.2) _ hd.2.2 V
  have hs := p.component_near hf hg hy (k+1) (prepend j v)
    (A := fun s y => restrictArr (p.N s y) (nextArr (b.D s y))) he
  filter_upwards [hs,p.lift_near hf hg hy] with z hz hm
  have hp (i) : proj (p.N z.1 z.2) (p.moving z i) = p.moving z i := by
    unfold Point.moving
    rw [← hm.2.2.2.1,← hm.2.2.1]
    exact proj_push (p.lift z).unit _
  rw [hz]
  change b.D z.1 z.2 (proj (p.N z.1 z.2) (p.moving z j))
    (fun i => proj (p.N z.1 z.2) (p.moving z (v i))) = _
  simp only [hp]
  rfl


def dB (i : Fin (m+1)) := _root_.deriv (Function.uncurry b.D ∘ p.line i) 0

lemma alongD (hf : closedMCF (Ico 0 T) F) (i : Fin (m+1)) :
    HasDerivAt (Function.uncurry b.D ∘ p.line i) (b.dB i) 0 := by
  obtain ⟨_,_,hd⟩ := ambientDerivative hf.2 p.mem p.hn b.rd
  have h := (hd.self_of_nhdsWithin ⟨p.mem,trivial⟩).1
  exact (coordCurve_deriv hf.1.2 h (p.e i)).differentiableAt.hasDerivAt

lemma alongA (hf : closedMCF (Ico 0 T) F) (i : Fin (m+1)) :
    HasDerivAt (Function.uncurry b.A ∘ p.line i) (b.B (p.push i)) 0 := by
  have h := b.deriv.self_of_nhdsWithin ⟨p.mem,trivial⟩
  unfold B Point.push
  rw [h.2.2]
  exact coordCurve_deriv hf.1.2 h.1 _

lemma slot (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (i : Fin (m+1)) (v : Components m k) (l : Fin (2+k)) :
    b.B (p.push i) (Function.update (p.push ∘ v) l p.normal) =
      ∑ j, II J i j p * J k (Function.update v l j) p := by
  have ht := b.rep.and p.hn.2
  rw [nhdsWithin_eq_nhds.mpr p.interior] at ht
  have h := normalSlot_deriv (b.alongA hf i) (p.normal_velocity hf i).1
    (((p.space_tendsto i hf).eventually ht).mono fun _ e => ⟨e.1.1,e.2.1⟩) (p.push ∘ v) l
  rw [Function.comp_apply,Function.comp_apply,p.line_zero] at h
  refine h.trans ((p.slotExpand hf hg b.tan b.val v l (p.vel i)).trans ?_)
  simp only [(p.normal_velocity hf i).2]

lemma secondValue (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (i j : Fin (m+1)) (v : Components m k) :
    J (k+2) (prepend i (prepend j v)) p =
      b.dB i (p.push j) (p.push ∘ v) +
        ∑ l, II J i (v l) p * ∑ a, II J j a p * J k (Function.update v l a) p := by
  have h := (b.alongD hf i).clm_apply (p.moving_velocity hf i j)
  have h0 : ∀ a, p.moving (p.line i 0) a = p.push a := by
    intro a
    rw [p.line_zero]
    exact p.slide_self a
  have hD : (Function.uncurry b.D ∘ p.line i) 0 = b.B := by
    rw [Function.comp_apply,p.line_zero]; rfl
  rw [h0,hD,map_smul,b.zero,smul_zero,add_zero] at h
  have he := eval_deriv (n := fun _ => p.normal) (c := fun l => II J i (v l) p) h
    (V := fun l r => p.moving (p.line i r) (v l)) (fun l => p.moving_velocity hf i (v l))
  have eq := (b.next hf hg hy j v).comp_tendsto (p.space_tendsto i hf)
  have hd := (spatialShift hf hg hy i (k+1) (prepend j v) p).unique
    (he.congr_of_eventuallyEq eq)
  simp only [h0,hD] at hd
  rw [hd]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ =>
    congrArg (_ * ·) (b.slot hf hg j v l))

open private slice invSmooth invNear from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

lemma coordinateSecond {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : M} (hb : M.model.boundary M = ∅) {A : M → E}
    (hs : ContDiffAt ℝ 2 (localRep x A) (pt x)) (u₀ v₀ : Tangent M x) :
    HasDerivAt (fun r => let z := coordCurve x u₀ r; (show E from mfderiv M.model 𝓘(ℝ,E) A z (extend x v₀ z)))
      (fderiv ℝ (fderiv ℝ (localRep x A)) (pt x) (components x x u₀) (components x x v₀)) 0 := by
  let a := localRep x A
  let w := components x x v₀
  let u := components x x u₀
  let c := fun r : ℝ => pt x + r • u
  have hc : HasDerivAt c u 0 := by
    simpa only [zero_add,one_smul] using! (hasDerivAt_const (0:ℝ) (pt x)).add
      ((hasDerivAt_id' (0:ℝ)).smul_const u)
  have h0 : c 0 = pt x := by simp [c]

  have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hc' : DifferentiableAt ℝ (fderiv ℝ a) (c 0) := by rw [h0]; exact hd
  have h₂ := (hc'.hasFDerivAt.comp_hasDerivAt (0:ℝ) hc).clm_apply (hasDerivAt_const 0 w)
  rw [map_zero,add_zero,h0] at h₂
  apply h₂.congr_of_eventuallyEq
  have hct : Tendsto c (𝓝 0) (𝓝 (pt x)) := h0 ▸ hc.continuousAt.tendsto
  have hne : ∀ᶠ z in 𝓝 (pt x), DifferentiableAt ℝ a z :=
    (hs.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  let e := extChartAt M.model x
  have hm : e.target ∈ 𝓝 (pt x) := by
    let _ := ModelWithCorners.Boundaryless.of_boundary_eq_empty hb
    have a₀ := extChartAt_target_mem_nhdsWithin (I := M.model) x
    rwa [nhdsWithin_eq_nhds.mpr (range_mem_nhds_isInteriorPoint BoundarylessManifold.isInteriorPoint)] at a₀
  filter_upwards [hct.eventually hne,hct hm]
    with r hr hm'
  let z := e.symm (c r)
  have hz : z ∈ e.source := e.map_target hm'
  have hez : e z = c r := e.right_inv hm'
  have hd' : DifferentiableAt ℝ a (e z) := by rw [hez]; exact hr
  have hw : components x z (extend x v₀ z) = w :=
    ((isInvertible_mfderiv_extChartAt hz).inverse_apply_eq.mp rfl).symm
  have eq := chartDiff (A := fun _ => A) (s := 0) hz hd' (extend x v₀ z)
  rw [hw] at eq
  exact eq.trans (congrArg (fun y => fderiv ℝ a y w) hez)

lemma alongChart (hf : closedMCF (Ico 0 T) F) (i j : Fin (m+1)) :
    b.dB i (p.push j) + b.B (acceleration (F p.t) p.x (p.e i) (p.e j)) =
      fderiv ℝ (fderiv ℝ (localRep p.x (b.A p.t))) (pt p.x)
        (components p.x p.x (p.e i)) (components p.x p.x (p.e j)) := by
  have hp := pushDiff (sliceRep hf.2 p.mem p.x) (p.e j)
  have h₁ := (b.alongD hf i).clm_apply (coordCurve_deriv hf.1.2 hp.1 (p.e i))
  have hD : (Function.uncurry b.D ∘ p.line i) 0 = b.B := by
    rw [Function.comp_apply,p.line_zero]; rfl
  have hV : ((fun y => differential (F p.t) y (extend p.x (p.e j) y)) ∘
      coordCurve p.x (p.e i)) 0 = p.push j := by
    rw [Function.comp_apply,coordCurve_zero,Transport.Native.extend_self]; rfl
  rw [hV,hD] at h₁
  change HasDerivAt _ (b.dB i (p.push j) + b.B (differential
    (fun y => differential (F p.t) y (extend p.x (p.e j) y)) p.x (p.e i))) 0 at h₁
  rw [hp.2] at h₁
  apply h₁.unique
  have hs : ContDiffAt ℝ 2 (localRep p.x (b.A p.t)) (pt p.x) :=
    (slice p.mem (regPull hf.1.2 b.ra)).of_le (by simp)
  apply (coordinateSecond hf.1.2 hs (p.e i) (p.e j)).congr_of_eventuallyEq
  have he := (nearSlice b.deriv).self_of_nhdsWithin ⟨p.mem,trivial⟩
  filter_upwards [(coordCurve_tendsto hf.1.2 (p.e i)).eventually he] with r hr
  exact hr.2.2 _

lemma symm (hf : closedMCF (Ico 0 T) F) (i j : Fin (m+1)) :
    b.dB i (p.push j) = b.dB j (p.push i) := by
  have hs : ContDiffAt ℝ 2 (localRep p.x (b.A p.t)) (pt p.x) :=
    (slice p.mem (regPull hf.1.2 b.ra)).of_le (by simp)
  have h := b.alongChart hf i j
  have hacc : acceleration (F p.t) p.x (p.e i) (p.e j) =
      acceleration (F p.t) p.x (p.e j) (p.e i) :=
    (sliceRep hf.2 p.mem p.x).isSymmSndFDerivAt (by simp) _ _
  rw [hs.isSymmSndFDerivAt (by simp) (components p.x p.x (p.e i))
    (components p.x p.x (p.e j)),← b.alongChart hf j i,hacc] at h
  exact add_right_cancel h

end JetData

theorem spatialBracket (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (k : ℕ) (i j : Fin (m+1)) (v : Components m k) :
    swap J k i j v = rotate J k v (gaussRotation J i j) := by
  funext q
  obtain ⟨b⟩ := jetDataExists q hf hg k
  simp only [swap,Pi.sub_apply,b.secondValue hf hg hy,b.symm hf i j,add_sub_add_left_eq_sub,
    rotate,Finset.sum_apply,Pi.mul_apply,gaussRotation]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

end Spacetime

section SpaceTimePartials
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : ℝ × E → B} {t : ℝ} {x : E}

lemma crossDerivative (hf : ContDiffAt ℝ 2 f (t,x)) (u : E) :
    HasDerivAt (fun s => fderiv ℝ (fun z => f (s,z)) x u)
      (fderiv ℝ (fun z => deriv (fun s => f (s,z)) t) x u) t ∧
    DifferentiableAt ℝ (fun z => deriv (fun s => f (s,z)) t) x := by
  have he := (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt (by simp)
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h₁ := hd.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,x)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x))
  have h₂ := hd.hasFDerivAt.comp (f := fun z => (t,z)) x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  have a := h₁.clm_apply (hasDerivAt_const t ((0:ℝ),u))
  have b := h₂.clm_apply (hasFDerivAt_const (𝕜 := ℝ) ((1:ℝ),(0:E)) x)
  have eq : (fun z => deriv (fun s => f (s,z)) t) =ᶠ[𝓝 x]
      fun z => fderiv ℝ f (t,z) (1,0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually he] with z hz
    exact (hz.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,z)) t
      (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t z))).deriv
  have hb := b.congr_of_eventuallyEq eq
  refine ⟨?_,hb.differentiableAt⟩
  rw [hb.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,zero_apply,add_apply,
    ContinuousLinearMap.flip_apply,map_zero,zero_add]
  rw [hf.isSymmSndFDerivAt (by simp) ((0:ℝ),u) (1,0)]
  rw [map_zero,add_zero] at a
  apply a.congr_of_eventuallyEq
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually he] with s hs
  exact congrArg (fun L : E →L[ℝ] B => L u)
    (hs.hasFDerivAt.comp (f := fun z => (s,z)) x
      ((hasFDerivAt_const (𝕜 := ℝ) s x).prodMk (hasFDerivAt_id x))).fderiv

end SpaceTimePartials

section TimeVelocity
open private sliceRep meanEq diffTime rep pt mixed smoothRep from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
local notation "J" => componentsAt F T g
variable (p : Point F T g)

lemma Point.meanValue (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) :
    mean J p = scalarMean (F p.t) p.x p.normal := by
  have he : gram (g p.t) p.x (basis p.x) = inducedGram (F p.t) p.x (basis p.x) := by
    ext i j
    exact hg p.t p.mem p.x _ _
  have h := p.he.trace (fun u v => flowSecondForm (F p.t) p.x p.normal u v)
  have hl (v : Tangent M p.x) : ∃ a : Cotangent M p.x,
      ∀ u, a u = flowSecondForm (F p.t) p.x p.normal u v := by
    refine ⟨(g p.t).g p.x (shape (g p.t) (F p.t) p.normal v),fun u => ?_⟩
    rw [(g p.t).symm,shape,formSharp]
  have hr (u : Tangent M p.x) : ∃ a : Cotangent M p.x,
      ∀ v, a v = flowSecondForm (F p.t) p.x p.normal u v := by
    obtain ⟨a,ha⟩ := hl u
    exact ⟨a,fun v => (ha v).trans (formSymm hf p.mem _ _ _)⟩
  have ht := h hl hr
  rw [traceMetric,he] at ht
  rw [mean,Finset.sum_apply]
  exact ht.symm

def Point.normalTime := deriv (fun s => p.N s p.x) p.t

lemma Point.normal_time_deriv :
    HasDerivAt (fun s => p.N s p.x) p.normalTime p.t :=
  (p.time_reg (A := p.N) p.hn.1).hasDerivAt

lemma Point.mean_deriv (hf : closedMCF (Ico 0 T) F) (hg : Induced F (Ico 0 T) g)
    (hy : Represents F T g y) (i : Fin (m+1)) :
    HasDerivAt (mean J ∘ p.spacePath i) (meanD J i p) 0 := by
  have h := (spatialDirection F T g i).sum
    (a := fun a => II J a a) (b := fun a => J 1 (prepend i ![a,a]))
    (fun a => spatialShift hf hg hy i 0 ![a,a])
  exact h p

lemma Point.timeCoeff (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (i : Fin (m+1)) :
    -⟪p.normalTime,p.push i⟫_ℝ = meanD J i p := by
  let v := p.e i
  let V := rep (meanVector (F p.t)) p.x
  let Z := fderiv ℝ V (pt p.x) (components p.x p.x v)
  have hV := (mixed hf.2.1 hf.2.2.1 p.mem (smoothRep hf.2 p.mem p.x) V
    (fun z => hp _ p.mem ((extChartAt M.model p.x).symm z))).1
  have htime := (diffTime hf.2 hp p.mem p.x v).hasDerivAt (Ico_mem_nhds p.ht.1 p.ht.2)
  have hunit := p.hn.2
  rw [nhdsWithin_eq_nhds.mpr p.interior] at hunit
  have he : (fun s => ⟪p.N s p.x,differential (F s) p.x v⟫_ℝ) =ᶠ[𝓝 p.t] fun _ => 0 := by
    filter_upwards [p.time_tendsto.eventually hunit] with s hs
    rw [real_inner_comm]
    exact hs.2 _
  have eq := (p.normal_time_deriv.inner ℝ htime).unique
    ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq he)
  let c := fun r : ℝ => pt p.x + r • components p.x p.x v
  have hc : HasDerivAt c (components p.x p.x v) 0 := by
    simpa only [zero_add,one_smul] using! (hasDerivAt_const (0:ℝ) (pt p.x)).add
      ((hasDerivAt_id' (0:ℝ)).smul_const (components p.x p.x v))
  have h0 : c 0 = pt p.x := by simp [c]
  have hD : DifferentiableAt ℝ V (c 0) := by rw [h0]; exact hV.differentiableAt (by simp)
  have hz := hD.hasFDerivAt.comp_hasDerivAt (0:ℝ) hc
  rw [h0] at hz
  have hn := (p.normal_velocity hf i).1
  have ha := (p.mean_deriv hf hg hy i).smul hn
  have hx : V ∘ c =ᶠ[𝓝 0] (mean J ∘ p.spacePath i) • (Function.uncurry p.N ∘ p.line i) := by
    filter_upwards [(p.space_tendsto i hf).eventually (p.lift_near hf hg hy)] with r hr
    let q := p.spacePath i r
    change meanVector (F p.t) (coordCurve p.x (p.e i) r) = mean J q • p.N p.t (coordCurve p.x (p.e i) r)
    rw [q.meanValue hf hp hg,← show q.normal = p.N p.t (coordCurve p.x (p.e i) r) from hr.2.2.1,
      ← meanEq hf.2 hp q.mem q.unit,show q.t = p.t from hr.1,show q.x = coordCurve p.x (p.e i) r from hr.2.1]
  have hz' := hz.unique (ha.congr_of_eventuallyEq hx)
  have he' : (fun r => ⟪(Function.uncurry p.N ∘ p.line i) r,
      (Function.uncurry p.N ∘ p.line i) r⟫_ℝ) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [(p.space_tendsto i hf).eventually hunit] with r hr
    rw [real_inner_self_eq_norm_sq,show ‖(Function.uncurry p.N ∘ p.line i) r‖ = 1 from hr.1,one_pow]
  have hu := (hn.inner ℝ hn).unique ((hasDerivAt_const _ (1:ℝ)).congr_of_eventuallyEq he')
  have hn0 : (Function.uncurry p.N ∘ p.line i) 0 = p.normal := by
    rw [Function.comp_apply,p.line_zero]; rfl
  rw [hn0,real_inner_comm p.normal (p.vel i)] at hu
  have hperp : ⟪p.normal,p.vel i⟫_ℝ = 0 := by linarith
  change ⟪p.normal,Z⟫_ℝ + ⟪p.normalTime,p.push i⟫_ℝ = 0 at eq
  change Z = _ at hz'
  rw [hz',hn0,inner_add_right,real_inner_smul_right,real_inner_smul_right,hperp,
    real_inner_self_eq_norm_sq,p.unit.1] at eq
  linarith

end TimeVelocity

section NearTime
open private pt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {p : Point F T g}

lemma nearRegular (hf : closedMCF (Ico 0 T) F)
    {A : ℝ → M → B} (ha : Reg (Ico 0 T) p.t p.x A) :
    ∀ᶠ z in 𝓝 (p.t,p.x), ContinuousAt (Function.uncurry A) z ∧
      DifferentiableAt ℝ (fun s => A s z.2) z.1 := by
  let e := extChartAt M.model p.x
  have hc : ContDiffAt ℝ 2 (pull p.x A) (p.t,pt p.x) :=
    ((regPull hf.1.2 ha).contDiffAt (prod_mem_nhds (Ico_mem_nhds p.ht.1 p.ht.2) univ_mem)).of_le
      (by simp)
  have hd := (hc.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)
  have he : ∀ᶠ z : ℝ × M in 𝓝 (p.t,p.x), z.2 ∈ e.source :=
    continuousAt_snd.eventually ((isOpen_extChartAt_source p.x).mem_nhds (mem_extChartAt_source p.x))
  filter_upwards [he,(chartSmooth p.t p.x).continuousAt.eventually hd] with z hz h
  constructor
  · have hch : ContinuousAt (chartMap p.x) z :=
      continuousAt_fst.prodMk ((continuousAt_extChartAt' hz).comp continuousAt_snd)
    apply (h.continuousAt.comp hch).congr
    filter_upwards [continuousAt_snd.eventually ((isOpen_extChartAt_source p.x).mem_nhds hz)]
      with w hw
    exact congrArg (A w.1) (e.left_inv hw)
  · have H : DifferentiableAt ℝ (fun s => pull p.x A (s,e z.2)) z.1 :=
      h.comp (f := fun s => (s,e z.2)) z.1 (differentiableAt_id.prodMk (differentiableAt_const _))
    change DifferentiableAt ℝ (fun s => A s (e.symm (e z.2))) z.1 at H
    rwa [e.left_inv hz] at H

lemma matchGerm {q : Point F T g} (hf : closedMCF (Ico 0 T) F)
    (hn : ∀ᶠ z in 𝓝 (q.t,q.x), unitNormal (F z.1) z.2 (p.N z.1 z.2))
    (hc : ContinuousAt (Function.uncurry p.N) (q.t,q.x))
    (he : q.normal = p.N q.t q.x) :
    ∀ᶠ z in 𝓝 (q.t,q.x), q.N z.1 =ᶠ[𝓝 z.2] p.N z.1 := by
  have h := q.hn.2
  rw [nhdsWithin_eq_nhds.mpr q.interior] at h
  have h0 : Function.uncurry q.N (q.t,q.x) + Function.uncurry p.N (q.t,q.x) ≠ 0 := by
    change q.normal + p.N q.t q.x ≠ 0
    rw [← he,← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by rw [q.unit.1]; norm_num))
  have heq : ∀ᶠ z in 𝓝 (q.t,q.x), q.N z.1 z.2 = p.N z.1 z.2 := by
    filter_upwards [h,hn,(q.normalAt.continuousAt.add hc).eventually_ne h0,q.interior]
      with z hq hp hz hm
    exact (normal_sign (hf.2.2.2.2 _ hm.1).1 hp hq).resolve_right
      (fun hneg => hz (by change q.N z.1 z.2 + p.N z.1 z.2 = 0; rw [hneg,neg_add_cancel]))
  filter_upwards [eventually_eventually_nhds.mpr heq] with z hz
  exact (continuousAt_const.prodMk continuousAt_id).eventually hz

end NearTime

section TimeJetData
local notation "J" => componentsAt F T g
local notation "W" => timeJet F T g
open private pt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation

lemma ambientTimeValue (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y)
    (p : Point F T g) {k : ℕ} (v : Components m k)
    (A : ℝ → M → Arr m (2+k)) (ha : DifferentiableAt ℝ (fun s => A s p.x) p.t)
    (ht : Tangential p.normal (A p.t p.x))
    (he : ∀ᶠ s in 𝓝 p.t, ∀ V, jet (g s) (F s) (p.N s) k p.x V =
      A s p.x (fun l => differential (F s) p.x (V l))) :
    W k v p = (deriv (fun s => A s p.x) p.t) (p.push ∘ v) := by
  let V := fun j s => differential (F s) p.x (p.linearFrame s (v j))
  have hv (j) : ∃ c : ℝ, HasDerivAt (V j) (c • p.normal) p.t := affinePush p hf hp hg _
  have hd := eval_normal_deriv p.unit.1 ha ht hv
  have h0 : (fun j => V j p.t) = p.push ∘ v := by
    simp only [V,p.linearFrame_at]
    rfl
  rw [h0] at hd
  apply (affineComponents p hf hp hg hy k v).unique
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with s hs
  exact hs _

namespace JetData
variable {p : Point F T g} {k : ℕ} (b : JetData p k)

def dot (z : M) := _root_.deriv (fun s => b.A s z) p.t
def timeD := _root_.deriv (fun s => b.D s p.x) p.t
def cross (i : Fin (m+1)) :=
  fderiv ℝ (localRep p.x b.dot) (pt p.x) (components p.x p.x (p.e i))

lemma dotNear (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (v : Components m k) :
    ∀ᶠ z in 𝓝 p.x, W k v (p.lift (p.t,z)) = b.dot z (p.moving (p.t,z) ∘ v) := by
  have h := p.hn.2.and b.rep
  rw [nhdsWithin_eq_nhds.mpr p.interior] at h
  have hz : Tendsto (fun z => (p.t,z)) (𝓝 p.x) (𝓝 (p.t,p.x)) :=
    (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [hz.eventually (p.lift_near hf hg hy),
    hz.eventually (eventually_eventually_nhds.mpr h),
    hz.eventually (nearRegular (p := p) hf b.ra),
    hz.eventually (nearRegular (p := p) hf (A := p.N) p.hn.1)] with z hl hnear ha hn
  let q := p.lift (p.t,z)
  have hqt : q.t = p.t := hl.1
  have hqx : q.x = z := hl.2.1
  have hq : q.normal = p.N q.t q.x := by rw [hqt,hqx]; exact hl.2.2.1
  have h' : ∀ᶠ u in 𝓝 (q.t,q.x), unitNormal (F u.1) u.2 (p.N u.1 u.2) ∧
      Tangential (p.N u.1 u.2) (b.A u.1 u.2) ∧
      ∀ V, jet (g u.1) (F u.1) (p.N u.1) k u.2 V =
        b.A u.1 u.2 (fun l => differential (F u.1) u.2 (V l)) := by
    rw [hqt,hqx]; exact hnear
  have hgerm := matchGerm (p := p) (q := q) hf (h'.mono fun _ hu => hu.1)
    (by rw [hqt,hqx]; exact hn.1) hq
  have hd : DifferentiableAt ℝ (fun s => b.A s q.x) q.t := by rw [hqt,hqx]; exact ha.2
  have ht : Tangential q.normal (b.A q.t q.x) := by rw [hq]; exact h'.self_of_nhds.2.1
  refine (ambientTimeValue hf hp hg hy q v b.A hd ht ?_).trans ?_
  · filter_upwards [q.time_tendsto.eventually hgerm,q.time_tendsto.eventually h'] with s hs hs'
    intro V
    rw [jet_congr _ _ k hs]
    exact hs'.2.2 V
  · have heq : q.push = p.moving (p.t,z) := funext hl.2.2.2.1
    rw [heq,hqt,hqx]
    rfl

lemma timeSlot (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y)
    (v : Components m k) (l : Fin (2+k)) :
    b.dot p.x (Function.update (p.push ∘ v) l p.normal) =
      ∑ j, meanD J j p * J k (Function.update v l j) p := by
  have ht := b.rep.and p.hn.2
  rw [nhdsWithin_eq_nhds.mpr p.interior] at ht
  have h := normalSlot_deriv (p.time_reg b.ra).hasDerivAt p.normal_time_deriv
    ((p.time_tendsto.eventually ht).mono fun _ e => ⟨e.1.1,e.2.1⟩) (p.push ∘ v) l
  refine h.trans ((p.slotExpand hf hg b.tan b.val v l p.normalTime).trans ?_)
  simp only [p.timeCoeff hf hp hg hy]

lemma crossPartial (hf : closedMCF (Ico 0 T) F) (i : Fin (m+1)) :
    HasDerivAt (fun s => fderiv ℝ (localRep p.x (b.A s)) (pt p.x) (components p.x p.x (p.e i)))
      (b.cross i) p.t ∧ DifferentiableAt ℝ (localRep p.x b.dot) (pt p.x) := by
  have h : ContDiffAt ℝ 2 (pull p.x b.A) (p.t,pt p.x) :=
    ((regPull hf.1.2 b.ra).contDiffAt
      (prod_mem_nhds (Ico_mem_nhds p.ht.1 p.ht.2) univ_mem)).of_le (by simp)
  exact crossDerivative h (components p.x p.x (p.e i))

lemma crossLine (hf : closedMCF (Ico 0 T) F) (i : Fin (m+1)) :
    HasDerivAt (b.dot ∘ coordCurve p.x (p.e i)) (b.cross i) 0 := by
  let u := components p.x p.x (p.e i)
  let c := fun r : ℝ => pt p.x + r • u
  have hc : HasDerivAt c u 0 := by
    simpa only [zero_add,one_smul] using! (hasDerivAt_const (0:ℝ) (pt p.x)).add
      ((hasDerivAt_id' (0:ℝ)).smul_const u)
  have h0 : c 0 = pt p.x := by simp [c]
  have hd : DifferentiableAt ℝ (localRep p.x b.dot) (c 0) := by
    rw [h0]; exact (b.crossPartial hf i).2
  have h := hd.hasFDerivAt.comp_hasDerivAt (0:ℝ) hc
  rw [h0] at h
  exact h

open private diffTime from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MeanVariation
lemma crossTime (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (i : Fin (m+1)) :
    b.timeD (p.push i) = b.cross i + b.B (differential (F p.t) p.x (p.speed (p.e i))) := by
  have hd := (p.time_reg b.rd).hasDerivAt.clm_apply
    ((diffTime hf.2 hp p.mem p.x (p.e i)).hasDerivAt (Ico_mem_nhds p.ht.1 p.ht.2))
  have he : (fun s => b.D s p.x (differential (F s) p.x (p.e i))) =ᶠ[𝓝 p.t]
      (fun s => fderiv ℝ (localRep p.x (b.A s)) (pt p.x) (components p.x p.x (p.e i))) := by
    have h := b.deriv
    rw [nhdsWithin_eq_nhds.mpr p.interior] at h
    filter_upwards [p.time_tendsto.eventually h] with s hs
    exact (hs.2.2 _).trans (repDeriv (repDiff hf.1.2 hs.1) _).symm
  have eq := hd.unique ((b.crossPartial hf i).1.congr_of_eventuallyEq he)
  have hv := parallelNormal (hf.2.2.2.2 p.t p.mem).1 p.unit _ (meanDerivativePair p hf hp hg (p.e i))
  have h0 := congrArg b.B hv
  rw [map_add,map_smul,b.zero,smul_zero] at h0
  rw [← eq]
  change b.timeD (p.push i) = b.timeD (p.push i) + b.B _ + b.B _
  rw [add_assoc,h0,add_zero]

lemma speedTerm (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (i : Fin (m+1))
    (v : Components m k) :
    b.B (differential (F p.t) p.x (p.speed (p.e i))) (p.push ∘ v) =
      ∑ j, mean J p * II J i j p * J (k+1) (prepend j v) p := by
  let L := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (2+k) => Ambient m) ℝ
    (p.push ∘ v)).comp b.B
  let w := (InnerProductSpace.toDual ℝ (Ambient m)).symm L
  have hw (a : Ambient m) : ⟪w,a⟫_ℝ = L a := InnerProductSpace.toDual_symm_apply
  have hn : ⟪w,p.normal⟫_ℝ = 0 := by
    rw [hw]
    change b.B p.normal _ = _
    rw [b.zero]; rfl
  let z := differential (F p.t) p.x (p.speed (p.e i))
  have he := p.he.ambient (hf.2.2.2.2 p.t p.mem).1 (hg p.t p.mem p.x) p.unit z w hn
  rw [real_inner_comm w z,hw] at he
  refine he.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
  have hq : J (k+1) (prepend j v) p = L (p.push j) := by
    have e := (b.next hf hg hy j v).eq_of_nhds
    rw [Function.comp_apply,p.lift_self] at e
    have em : p.moving (p.t,p.x) = p.push := funext fun _ => p.slide_self _
    rw [em] at e
    exact e
  rw [hw,hq,Point.meanValue p hf hp hg]
  apply congrArg (· * L (p.push j))
  unfold z
  rw [← hg p.t p.mem,Point.speed,map_smul,LinearMap.smul_apply,smul_eq_mul,
    (g p.t).symm,shape,formSharp,formSymm hf p.mem p.normal (p.e j)]
  rfl


lemma timeOfSpace (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (i : Fin (m+1))
    (v : Components m k) :
    W (k+1) (prepend i v) p =
      (b.cross i (p.push ∘ v) +
        ∑ j, mean J p * II J i j p * J (k+1) (prepend j v) p) +
      ∑ l, meanD J (v l) p * ∑ j, II J i j p * J k (Function.update v l j) p := by
  let V := fun j s => p.moving (s,p.x) j
  have hu := p.hn.2
  rw [nhdsWithin_eq_nhds.mpr p.interior] at hu
  have hv (j) : HasDerivAt (V j) (meanD J j p • p.normal) p.t := by
    rw [← p.timeCoeff hf hp hg hy]
    exact slide_velocity ((p.time_tendsto.eventually hu).mono fun s hs => hs.1)
      p.normal_time_deriv p.unit.1 (p.push j) (p.unit.2 _)
  have h := (p.time_reg b.rd).hasDerivAt.clm_apply (hv i)
  have h0 (j) : V j p.t = p.push j := p.slide_self _
  change HasDerivAt _ (b.timeD (V i p.t) + b.B (meanD J i p • p.normal)) p.t at h
  rw [h0,map_smul,b.zero,smul_zero,add_zero] at h
  have he := eval_deriv (n := fun _ => p.normal) (c := fun l => meanD J (v l) p) h
    (V := fun l => V (v l)) (fun l => hv (v l))
  have hd := (temporalJet hf hg hy (k+1) (prepend i v) p).unique
    (he.congr_of_eventuallyEq ((b.next hf hg hy i v).comp_tendsto p.time_tendsto))
  have hz : (fun l => V (v l) p.t) = p.push ∘ v := funext fun _ => h0 _
  rw [hz,h0,b.crossTime hf hp hg,add_apply,b.speedTerm hf hp hg hy] at hd
  rw [hd]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ =>
    congrArg (_ * ·) (b.slot hf hg i v l))

lemma spaceOfTime (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (i : Fin (m+1))
    (v : Components m k) :
    HasDerivAt (W k v ∘ p.spacePath i)
      (b.cross i (p.push ∘ v) +
        ∑ l, II J i (v l) p * ∑ j, meanD J j p * J k (Function.update v l j) p) 0 := by
  have h := eval_deriv (n := fun _ => p.normal) (c := fun l => II J i (v l) p)
    (b.crossLine hf i) (V := fun l r => p.moving (p.line i r) (v l))
    (fun l => p.moving_velocity hf i (v l))
  have h0 : (fun l => p.moving (p.line i 0) (v l)) = p.push ∘ v := by
    rw [p.line_zero]
    exact funext fun _ => p.slide_self _
  rw [h0,Function.comp_apply,coordCurve_zero] at h
  simp_rw [b.timeSlot hf hp hg hy v] at h
  exact h.congr_of_eventuallyEq ((coordCurve_tendsto hf.1.2 (p.e i)).eventually
    (b.dotNear hf hp hg hy v))

end JetData

theorem timeBracket (hf : closedMCF (Ico 0 T) F) (hp : normalParametrization (Ico 0 T) F)
    (hg : Induced F (Ico 0 T) g) (hy : Represents F T g y) (k : ℕ)
    (i : Fin (m+1)) (v : Components m k) :
    (spatialDirection F T g i).D (W k v) (W (k+1) (prepend i v) - timeError J k i v) := by
  intro p
  obtain ⟨b⟩ := jetDataExists p hf hg k
  change HasDerivAt _ (W (k+1) (prepend i v) p - timeError J k i v p) 0
  rw [b.timeOfSpace hf hp hg hy]
  have hr : rotate J k v (temporalRotation J i) p =
      (∑ l, meanD J (v l) p * ∑ j, II J i j p * J k (Function.update v l j) p) -
      ∑ l, II J i (v l) p * ∑ j, meanD J j p * J k (Function.update v l j) p := by
    simp only [rotate,Finset.sum_apply,Pi.mul_apply,temporalRotation,Pi.sub_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [timeError,Pi.add_apply,Finset.sum_apply,Pi.mul_apply,hr]
  convert b.spaceOfTime hf hp hg hy i v using 1
  ring

theorem cubic : Specs.IndexGeometry.GEO12.MeanCubicEstimate.cubic := by
  intro M m T F g y hf hp hg hy hev
  exact cubicOfBrackets hf hp hg hy hev (spatialBracket hf hg hy) (timeBracket hf hp hg hy)

end TimeJetData
end IndexGeometry.GEO12.MeanCubicEstimate
