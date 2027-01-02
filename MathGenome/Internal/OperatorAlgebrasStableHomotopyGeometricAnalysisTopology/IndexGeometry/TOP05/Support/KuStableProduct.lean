import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuStableProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Configuration
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableModels JointGeometry.CWReplacement
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.KuStableProduct
open OrthogonalSpec ConfigurationSpec ConnectiveSpec KuStableProductSpec
open private basedPiMap_bijective_of_weakEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

def Positive (E : Spectrum.{0}) : Prop :=
  ∀ k, 0 < k → P202Specs.Topology.IsWeakHomotopyEquivalence (adjoint (E.structureMap k)).hom

def stepEquiv (E : Spectrum.{0}) (h : Positive E) (k d : ℕ) (hk : 0 < k) :
    Spaces.pi d (E.stage k) ≃ Spaces.pi (d+1) (E.stage (k+1)) :=
  (Equiv.ofBijective _ (basedPiMap_bijective_of_weakEquivalence
    (adjoint (E.structureMap k)) (h k hk) d)).trans (loopPiEquiv _ d)

open private continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

abbrev Cube (n : ℕ) := Fin n → I

private theorem snoc_cont {n : ℕ} {T : Type} [TopologicalSpace T]
    {f : T → Cube n} {u : T → I} (hf : Continuous f) (hu : Continuous u) :
    Continuous (fun t => (Fin.snoc (f t) (u t) : Cube (n+1))) := by
  apply continuous_pi
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp hf
  · simpa only [Fin.snoc_last]

variable {a v} (m : Mult a v) {i j : ℕ}

def leftCube (i j : ℕ) (w : Cube (i+j+2)) : Cube (i+1) :=
  Fin.snoc (fun r => w (Fin.castAdd j r).castSucc.castSucc) (w (Fin.last _))

def rightCube (i j : ℕ) (w : Cube (i+j+2)) : Cube (j+1) :=
  Fin.snoc (fun r => w (Fin.natAdd i r).castSucc.castSucc) (w (Fin.last _).castSucc)

abbrev bd (n : ℕ) := _root_.Cube.boundary (Fin n)
abbrev B (d l : ℕ) := CubicalLoop d (level l)

lemma bd_snoc {n} (x : Cube n) (s : I) :
    (Fin.snoc x s : Cube (n+1)) ∈ bd _ ↔ x ∈ bd n ∨ s = 0 ∨ s = 1 := by
  constructor
  · rintro ⟨r,h⟩
    rcases Fin.eq_castSucc_or_eq_last r with ⟨r,rfl⟩|rfl
    · exact Or.inl ⟨r,by simpa using h⟩
    · exact Or.inr (by simpa using h)
  · rintro (⟨r,h⟩|h)
    · exact ⟨r.castSucc,by simpa using h⟩
    · exact ⟨Fin.last _,by simpa using h⟩

lemma bd_split (x : Cube (i+j)) (h : x ∈ bd _) :
    (fun r => x (Fin.castAdd j r)) ∈ bd i ∨ (fun r => x (Fin.natAdd i r)) ∈ bd j := by
  obtain ⟨r,hr⟩ := h
  cases r using Fin.addCases with
  | left r => exact .inl ⟨r,hr⟩
  | right r => exact .inr ⟨r,hr⟩

/-- The two projections jointly detect the boundary, so a based pairing descends. -/
structure Cut (d p q : ℕ) where
  l : Cube d → Cube p
  r : Cube d → Cube q
  cl : Continuous l
  cr : Continuous r
  cover : ∀ x ∈ bd d, l x ∈ bd p ∨ r x ∈ bd q

def cut (i j : ℕ) : Cut (i+j+2) (i+1) (j+1) where
  l := leftCube i j
  r := rightCube i j
  cl := snoc_cont (continuous_pi fun _ => continuous_apply _) (continuous_apply _)
  cr := snoc_cont (continuous_pi fun _ => continuous_apply _) (continuous_apply _)
  cover := by
    intro x
    cases x using Fin.snocCases
    rename_i x s
    cases x using Fin.snocCases
    rename_i w t
    simp only [leftCube,rightCube,Fin.snoc_castSucc,Fin.snoc_last,bd_snoc]
    have := bd_split (i := i) (j := j) w
    tauto

variable {d p q l r : ℕ}

def paired (c : Cut d p q) (g : B p l) (k : B q r) : B d (l+r) := by
  refine ⟨⟨fun w => m.pair l r (g (c.l w)) (k (c.r w)), ?_⟩, ?_⟩
  · let F : C(Cube d,level l × level r) :=
      ⟨_, (g.val.continuous.comp c.cl).prodMk (k.val.continuous.comp c.cr)⟩
    exact (m.cont l r).comp (continuous_to_kification (K := CompHaus.of (Cube d)) F)
  · intro w hw
    change m.pair l r (g (c.l w)) (k (c.r w)) = _
    rcases c.cover w hw with h|h
    · rw [GenLoop.boundary g _ h]; exact m.left _ _ _
    · rw [GenLoop.boundary k _ h]; exact m.right _ _ _

lemma paired_congr (c : Cut d p q) {g g' : B p l} {k k' : B q r}
    (h : GenLoop.Homotopic g g') (e : GenLoop.Homotopic k k') :
    GenLoop.Homotopic (paired m c g k) (paired m c g' k') := by
  obtain ⟨H⟩ := h
  obtain ⟨K⟩ := e
  let F : C(I × Cube d,level l × level r) :=
    ⟨fun z => (H (z.1,c.l z.2),K (z.1,c.r z.2)),
      (H.continuous.comp (continuous_fst.prodMk (c.cl.comp continuous_snd))).prodMk
      (K.continuous.comp (continuous_fst.prodMk (c.cr.comp continuous_snd)))⟩
  refine ⟨⟨⟨⟨fun z => m.pair l r (H (z.1,c.l z.2)) (K (z.1,c.r z.2)),
    (m.cont l r).comp (continuous_to_kification (K := CompHaus.of (I × Cube d)) F)⟩,
    fun w => ?_,fun w => ?_⟩,?_⟩⟩
  · exact congrArg₂ (m.pair l r) (H.apply_zero _) (K.apply_zero _)
  · exact congrArg₂ (m.pair l r) (H.apply_one _) (K.apply_one _)
  intro t w hw
  change m.pair l r (H (t,c.l w)) (K (t,c.r w)) = paired m c g k w
  rw [GenLoop.boundary _ _ hw]
  rcases c.cover w hw with u|u
  · rw [H.eq_fst t u]; change m.pair l r (g _) _ = _
    rw [GenLoop.boundary g _ u]; exact m.left _ _ _
  · rw [K.eq_fst t u]; change m.pair l r _ (k _) = _
    rw [GenLoop.boundary k _ u]; exact m.right _ _ _

def cross (g : Rep i) (k : Rep j) : B (i+j+2) 2 := paired m (cut i j) g k
theorem cross_apply (g : Rep i) (k : Rep j) (w : Cube (i+j)) (s t : I) :
    cross m g k (Fin.snoc (Fin.snoc w t) s) =
      m.pair 1 1 (g (Fin.snoc (fun r => w (Fin.castAdd j r)) s))
        (k (Fin.snoc (fun r => w (Fin.natAdd i r)) t)) := by
  change m.pair 1 1 (g (leftCube i j _)) (k (rightCube i j _)) = _
  simp only [leftCube, rightCube, Fin.snoc_castSucc, Fin.snoc_last]

lemma cross_transL (g h : Rep i) (k : Rep j) :
    cross m (GenLoop.transAt (Fin.last i) g h) k =
    GenLoop.transAt (Fin.last _) (cross m g k) (cross m h k) := by
  apply GenLoop.ext
  intro w
  cases w using Fin.snocCases
  rename_i w s
  cases w using Fin.snocCases
  simp only [cross_apply,GenLoop.transAt,GenLoop.coe_copy,Fin.snoc_last,
    Fin.update_snoc_last]
  split
  · rename_i hpos; exact (ite_eq_left hpos).symm
  · rename_i hneg; exact (ite_eq_right hneg).symm

lemma cross_transR (g : Rep i) (k h : Rep j) :
    cross m g (GenLoop.transAt (Fin.last j) k h) =
    GenLoop.transAt (Fin.last _).castSucc (cross m g k) (cross m g h) := by
  apply GenLoop.ext
  intro w
  cases w using Fin.snocCases
  rename_i w s
  cases w using Fin.snocCases
  simp only [cross_apply,GenLoop.transAt,GenLoop.coe_copy,Fin.snoc_last,Fin.snoc_castSucc,
    ← Fin.snoc_update, Fin.update_snoc_last]
  split
  · rename_i hpos; exact (ite_eq_left hpos).symm
  · rename_i hneg; exact (ite_eq_right hneg).symm

abbrev P (d l : ℕ) := Spaces.pi d (level l)
def cp (i j : ℕ) : P (i+1) 1 → P (j+1) 1 → P (i+j+2) 2 :=
  Quotient.lift₂ (fun g k => Quotient.mk' (cross m g k)) fun _ _ _ _ h e =>
    Quotient.sound (paired_congr m (cut i j) h e)

lemma cp_mulL (x y : P (i+1) 1) (z : P (j+1) 1) :
    cp m i j (x*y) z = cp m i j x z * cp m i j y z := by
  refine Quotient.inductionOn₂ x y fun g h => Quotient.inductionOn z fun k => ?_
  refine (congrArg (fun x => cp m i j x (Quotient.mk' k)) (HomotopyGroup.mul_spec (i := Fin.last i) (p := g) (q := h))).trans ?_
  exact (congrArg Quotient.mk' (cross_transL m h g k)).trans
    (HomotopyGroup.mul_spec (p := cross m g k) (q := cross m h k)).symm

lemma cp_mulR (x : P (i+1) 1) (y z : P (j+1) 1) :
    cp m i j x (y*z) = cp m i j x y * cp m i j x z := by
  refine Quotient.inductionOn₂ y z fun g h => Quotient.inductionOn x fun k => ?_
  refine (congrArg (cp m i j (Quotient.mk' k)) (HomotopyGroup.mul_spec (i := Fin.last j) (p := g) (q := h))).trans ?_
  exact (congrArg Quotient.mk' (cross_transR m k h g)).trans
    (HomotopyGroup.mul_spec (p := cross m k g) (q := cross m k h)).symm

lemma exists_formula (hr : Representatives a v) (hs : Stages a v) :
    ∃ M : KuStableProductSpec.Products a v, Formula a v m M := by
  choose e he eg using hr
  choose f hf fg using hs
  have es (n : ℕ) (x y : PiK a v n) :
      (e n).symm (x+y) = (e n).symm x * (e n).symm y := by
    apply (e n).injective
    rw [he,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  let u (i j : ℕ) (x : PiK a v i) : PiK a v j →+ PiK a v (i+j) :=
    AddMonoidHom.mk' (fun y => f _ (cp m i j ((e i).symm x) ((e j).symm y))) (by
      intro y z
      rw [es,cp_mulR,hf])
  let M : KuStableProductSpec.Products a v := fun i j => AddMonoidHom.mk' (u i j) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    change f _ (cp m i j ((e i).symm (x+y)) ((e j).symm z)) =
      f _ (cp m i j ((e i).symm x) ((e j).symm z)) +
      f _ (cp m i j ((e i).symm y) ((e j).symm z))
    rw [es,cp_mulL,hf])
  refine ⟨M,?_⟩
  intro i j g k x y hx hy
  refine ⟨cross m g k,(fg _ _ _).mpr ?_,cross_apply m g k⟩
  change _ = f _ (cp m i j ((e i).symm x) ((e j).symm y))
  rw [← (eg i g x).mp hx,← (eg j k y).mp hy]
  exact congrArg (f _) (congrArg₂ (cp m i j) ((e i).symm_apply_apply (Quotient.mk' g)).symm ((e j).symm_apply_apply (Quotient.mk' k)).symm)

open IndexGeometry.TOP05.Convolution ConvolutionSpec

lemma join_assoc (x y z : V 1) : joinV x (joinV y z) = joinV (joinV x y) z := by
  ext i
  fin_cases i <;> rfl

lemma reassoc : re 1 1 1 = unit 3 := by
  apply jext
  intro x
  obtain ⟨y,t,rfl⟩ := decomp (a := 1) (b := 2) x
  obtain ⟨z,w,rfl⟩ := decomp (a := 1) (b := 1) t
  exact ⟨_,sRe y z w,join_assoc y z w ▸ sUnit _⟩

def line (t : ℝ) : V 1 := EuclideanSpace.single 0 t

lemma std1 (x : V 1) (t : ℝ) :
    sends (OnePoint.some (standard 1 t)) x (joinV (line t) x) := by
  refine ⟨_,rfl,?_⟩
  ext i
  fin_cases i
  · change t + 0 = t
    exact add_zero _
  · change 0 + x 0 = x 0
    exact zero_add _

lemma std2 (x y : V 1) (t : ℝ) :
    sends (OnePoint.some (standard 2 t)) (joinV x y) (joinV (m := 1) (n := 2) (line t) (joinV x y)) := by
  refine ⟨_,rfl,?_⟩
  ext i
  fin_cases i
  · change t + 0 = t
    exact add_zero _
  · change 0 + x 0 = x 0
    exact zero_add _
  · change 0 + y 0 = y 0
    exact zero_add _

lemma left_circle (s : I) : directSum (circle 1 s) (unit 1) = circle 2 s := by
  unfold circle
  split
  · apply jext
    intro x
    obtain ⟨y,z,rfl⟩ := decomp (a := 1) (b := 1) x
    refine ⟨_,(std1 y _).ds (sUnit z),?_⟩
    rw [← join_assoc]
    exact std2 y z _
  · rfl

def side (t : I) : J 2 3 := directSum (unit 1) (circle 1 t)

/-- Inserting t after the first coordinate and inserting s before all coordinates
produce the same Thom morphism when the earlier insertion is exchanged too. -/
lemma interchange (s t : I) :
    compose (side t) (circle 1 s) = compose (circle 2 s) (circle 1 t) := by
  unfold side circle
  split_ifs
  · apply jext
    intro x
    exact ⟨_,(std1 x _).comp ((sUnit _).ds (std1 x _)),(std1 x _).comp (std2 _ _ _)⟩
  all_goals rfl

variable (a : Action) (v : IsSpectrum (diagram a))

def up (g : B d l) : B (d+1) (l+1) :=
  mapLoop ((spectrum a v).obj.structureMap l) (suspendLoop g)

lemma up_apply (g : B d l) (w : Cube d) (s : I) :
    up a v g (Fin.snoc w s) = a (circle l s) (g w) := by
  change a (circle l ((Fin.snoc w s : Cube (d+1)) (Fin.last _))) (g (Fin.init (Fin.snoc w s : Cube (d+1)))) = _
  rw [Fin.snoc_last,Fin.init_snoc]

lemma up_iff (h : Positive (spectrum a v).obj) (hl : 0 < l) (g k : B d l) :
    GenLoop.Homotopic (up a v g) (up a v k) ↔ GenLoop.Homotopic g k := by
  let e := stepEquiv (spectrum a v).obj h l d hl
  have he (x : B d l) : e (Quotient.mk' x) = Quotient.mk' (up a v x) :=
    congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  constructor
  · intro H
    exact Quotient.exact (e.injective ((he g).trans ((Quotient.sound H).trans (he k).symm)))
  · intro H
    exact Quotient.exact ((he g).symm.trans ((congrArg e (Quotient.sound H)).trans (he k)))

lemma side_cont : Continuous side :=
  Enriched.dsC.comp (continuous_const.prodMk (continuous_circle 1))

def skip (w : Cube (d+3)) : Cube (d+2) :=
  Fin.snoc (fun i => w i.castSucc.castSucc) (w (Fin.last _))

/-- Replace b by a suspension through a relative homotopy. On that representative
interchange identifies the middle insertion with the standard second suspension. -/
lemma alternate {b : B (d+2) 2} {g : Rep d} (h : GenLoop.Homotopic (up a v g) b)
    (c : B (d+3) 3)
    (hc : ∀ (x : Cube (d+1)) (t s : I), c (Fin.snoc (Fin.snoc x t) s) =
      a (side t) (b (Fin.snoc x s))) :
    GenLoop.Homotopic (up a v (up a v g)) c := by
  obtain ⟨H⟩ := h
  let F (z : I × Cube (d+3)) := a (side (z.2 (Fin.last _).castSucc)) (H (z.1,skip z.2))
  have cs : Continuous (@skip d) :=
    snoc_cont (continuous_pi fun _ => continuous_apply _) (continuous_apply _)
  have cf : Continuous F := by
    have e : Continuous (fun z : I × Cube (d+3) => z.2 (Fin.last (d+1)).castSucc) := by fun_prop
    have u : Continuous (fun z : I × Cube (d+3) => H (z.1,skip z.2)) := by fun_prop
    exact (v.continuous 2 3).comp ((side_cont.comp e).prodMk u)
  have ev (u : I) (x : Cube (d+1)) (t s : I) :
      F (u,Fin.snoc (Fin.snoc x t) s) = a (side t) (H (u,Fin.snoc x s)) := by
    simp only [F,skip,Fin.snoc_last,Fin.snoc_castSucc]
  have start (w : Cube (d+3)) : F (0,w) = up a v (up a v g) w := by
    cases w using Fin.snocCases
    rename_i w s
    cases w using Fin.snocCases
    rename_i x t
    rw [ev,H.apply_zero,up_apply,up_apply]
    change a (side t) (up a v g (Fin.snoc x s)) = _
    rw [up_apply]
    exact (v.composition _ _ _).symm.trans ((congrArg (fun j => a j (g x))
      (interchange s t)).trans (v.composition _ _ _))
  refine ⟨⟨⟨⟨F,cf⟩,start,?_⟩,?_⟩⟩
  · intro w
    change F (1,w) = c w
    cases w using Fin.snocCases
    rename_i w s
    cases w using Fin.snocCases
    rw [ev,H.apply_one,hc]; rfl
  intro u w hw
  change F (u,w) = up a v (up a v g) w
  rw [← start]
  cases w using Fin.snocCases
  rename_i w s
  cases w using Fin.snocCases
  rename_i x t
  rw [ev,ev]
  change (Fin.snoc (Fin.snoc x t) s : Cube (d+3)) ∈ bd _ at hw
  rw [bd_snoc,bd_snoc] at hw
  by_cases ht : t = 0 ∨ t = 1
  · have e : side t = ∞ := by
      rcases ht with rfl|rfl <;> norm_num [side,circle,unit,directSum]
    rw [e]
    exact (v.infinity 2 3 _).trans (v.infinity 2 3 _).symm
  have hx : (Fin.snoc x s : Cube (d+2)) ∈ bd _ := (bd_snoc x s).mpr (by tauto)
  rw [H.eq_fst u hx,H.apply_zero]

def cutL (i j : ℕ) : Cut (i+j+3) (i+2) (j+1) where
  l w := Fin.snoc (leftCube i j (Fin.init w)) (w (Fin.last _))
  r w := rightCube i j (Fin.init w)
  cl := snoc_cont ((cut i j).cl.comp (continuous_pi fun _ => continuous_apply _)) (continuous_apply _)
  cr := (cut i j).cr.comp (continuous_pi fun _ => continuous_apply _)
  cover := by
    intro x
    cases x using Fin.snocCases
    rename_i w s
    simp only [Fin.init_snoc,Fin.snoc_last,bd_snoc]
    have h : w ∈ bd _ → leftCube i j w ∈ bd _ ∨ rightCube i j w ∈ bd _ := (cut i j).cover w
    tauto

def cutR (i j : ℕ) : Cut (i+j+3) (i+1) (j+2) where
  l w := leftCube i j (skip w)
  r w := Fin.snoc (rightCube i j (skip w)) (w (Fin.last _).castSucc)
  cl := (cut i j).cl.comp (snoc_cont (continuous_pi fun _ => continuous_apply _) (continuous_apply _))
  cr := snoc_cont ((cut i j).cr.comp (snoc_cont (continuous_pi fun _ => continuous_apply _)
    (continuous_apply _))) (continuous_apply _)
  cover := by
    intro x
    cases x using Fin.snocCases
    rename_i w s
    cases w using Fin.snocCases
    rename_i x t
    simp only [skip,Fin.snoc_castSucc,Fin.snoc_last,bd_snoc]
    have h : (Fin.snoc x s : Cube (i+j+2)) ∈ bd _ →
        leftCube i j (Fin.snoc x s) ∈ bd _ ∨ rightCube i j (Fin.snoc x s) ∈ bd _ :=
      (cut i j).cover _
    rw [bd_snoc] at h
    tauto

variable {a v} (m : Mult a v)

lemma pairL (g : Rep i) (k : Rep j) :
    up a v (cross m g k) = paired m (cutL i j) (up a v g) k := by
  apply GenLoop.ext
  intro w
  cases w using Fin.snocCases
  rename_i x s
  rw [up_apply]
  change a (circle 2 s) (m.pair 1 1 (g (leftCube i j x)) (k (rightCube i j x))) =
    m.pair 2 1 (up a v g ((cutL i j).l _)) (k ((cutL i j).r _))
  simp only [cutL,Fin.init_snoc,Fin.snoc_last,up_apply,← left_circle]
  exact (m.nat (circle 1 s) (unit 1) _ _).symm.trans
    (congrArg (m.pair 2 1 _) (v.identity _ _))

lemma pairR (g : Rep i) (k : Rep j) (x : Cube (i+j+1)) (t s : I) :
    paired m (cutR i j) g (up a v k) (Fin.snoc (Fin.snoc x t) s) =
      a (side t) (cross m g k (Fin.snoc x s)) := by
  change m.pair 1 2 (g ((cutR i j).l _)) (up a v k ((cutR i j).r _)) =
    a (side t) (m.pair 1 1 (g (leftCube i j (Fin.snoc x s))) (k (rightCube i j (Fin.snoc x s))))
  simp only [cutR,skip,Fin.snoc_last,Fin.snoc_castSucc,up_apply]
  exact (congrArg (fun y => m.pair 1 2 y _) (v.identity _ _).symm).trans
    (m.nat (unit 1) (circle 1 t) _ _)

def Matches (m : Mult a v) : Prop :=
  ∀ i j x y, atLabel (m.pair i j x y) = productAt x y

lemma strict (hm : Matches m) (x y z : Config 1) :
    m.pair 2 1 (m.pair 1 1 x y) z = m.pair 1 2 x (m.pair 1 1 y z) := by
  have eq (i j) (b : Config i) (c : Config j) : m.pair i j b c = Configuration.mul b c :=
    Configuration.config_ext ((hm i j b c).trans (Configuration.mul_formula b c).symm)
  rw [eq,eq,eq,eq,Configuration.mul_assoc_law,reassoc,Configuration.act_id]

variable {k : ℕ}

def tripleL (g : Rep i) (h : Rep j) (f : Rep k) : B (i+j+k+3) 3 :=
  paired m (cutL (i+j) k) (cross m g h) f

def tripleR (g : Rep i) (h : Rep j) (f : Rep k) : B (i+(j+k)+3) 3 :=
  paired m (cutR i (j+k)) g (cross m h f)

/-- Both iterated pairings read the cube as (w,u,t,s). Only the bracketing
of the three degree blocks in w changes. -/
lemma triple_eq (hm : Matches m) (g : Rep i) (h : Rep j) (f : Rep k)
    (w : Cube (i+j+k)) (w' : Cube (i+(j+k)))
    (hw : ∀ (r : Fin (i+j+k)) (r' : Fin (i+(j+k))), r.val = r'.val → w r = w' r') (u t s : I) :
    tripleL m g h f (Fin.snoc (Fin.snoc (Fin.snoc w u) t) s) =
    tripleR m g h f (Fin.snoc (Fin.snoc (Fin.snoc w' u) t) s) := by
  change m.pair 2 1 (cross m g h ((cutL (i+j) k).l _)) (f ((cutL (i+j) k).r _)) =
    m.pair 1 2 (g ((cutR i (j+k)).l _)) (cross m h f ((cutR i (j+k)).r _))
  simp only [cutL,cutR,leftCube,rightCube,skip,Fin.init_snoc,Fin.snoc_last,Fin.snoc_castSucc,
    cross_apply]
  refine (strict m hm _ _ _).trans ?_
  refine congrArg₂ (m.pair 1 2) (congrArg g ?_) (congrArg₂ (m.pair 1 1)
    (congrArg h ?_) (congrArg f ?_))
  all_goals
    apply congrArg (fun x => Fin.snoc x _)
    funext r
    apply hw
    simp [Nat.add_assoc]

lemma rep_exists (hr : Representatives a v) (n : ℕ) (x : PiK a v n) :
    ∃ g, Lift a v n g x := by
  obtain ⟨e,_,he⟩ := hr n
  obtain ⟨p,rfl⟩ := e.surjective x
  exact Quotient.inductionOn p fun g => ⟨g,(he _ _).mpr rfl⟩

lemma lift_hom (hs : Stages a v) {x : PiK a v i} {g : Rep i} {b : B (i+2) 2}
    (hg : Lift a v i g x) (hb : Stage a v i b x) :
    GenLoop.Homotopic (up a v g) b := by
  obtain ⟨c,hc,h⟩ := hg
  have ec : c = up a v g := GenLoop.ext _ _ h
  subst c
  obtain ⟨e,_,he⟩ := hs i
  exact Quotient.exact (e.injective (((he _ _).mp hc).trans ((he _ _).mp hb).symm))

lemma stage_cross {M : KuStableProductSpec.Products a v} (hf : Formula a v m M)
    {x : PiK a v i} {y : PiK a v j} {g : Rep i} {h : Rep j}
    (hg : Lift a v i g x) (hh : Lift a v j h y) :
    Stage a v (i+j) (cross m g h) (M i j x y) := by
  obtain ⟨b,hb,he⟩ := hf i j g h x y hg hh
  have eq : b = cross m g h := by
    apply GenLoop.ext
    intro w
    cases w using Fin.snocCases
    rename_i w s
    cases w using Fin.snocCases
    rw [he,cross_apply]
  exact eq ▸ hb

lemma compare_stage (hs : Stages a v) (hp : Positive (spectrum a v).obj)
    (e : i = j) {x : PiK a v i} {y : PiK a v j}
    {b : B (i+2) 2} {c : B (j+2) 2} (hb : Stage a v i b x) (hc : Stage a v j c y)
    {l : B (i+3) 3} {r : B (j+3) 3}
    (hl : GenLoop.Homotopic (up a v b) l) (hr : GenLoop.Homotopic (up a v c) r)
    (he : ∀ (w : Cube i) (w' : Cube j),
      (∀ (s : Fin i) (t : Fin j), s.val = t.val → w s = w' t) →
      ∀ u t s : I, l (Fin.snoc (Fin.snoc (Fin.snoc w u) t) s) =
        r (Fin.snoc (Fin.snoc (Fin.snoc w' u) t) s)) :
    cast (congrArg (fun n : ℕ => PiK a v n) e) x = y := by
  subst j
  have eq : l = r := by
    apply GenLoop.ext
    intro w
    cases w using Fin.snocCases
    rename_i w s
    cases w using Fin.snocCases
    rename_i w t
    cases w using Fin.snocCases
    exact he _ _ (fun p q h => congrArg _ (Fin.ext h)) _ _ _
  subst r
  have H := (up_iff a v hp (by decide : 0 < 2) b c).mp (hl.trans hr.symm)
  obtain ⟨f,_,hf⟩ := hs i
  exact ((hf _ _).mp hb).symm.trans ((congrArg f (Quotient.sound H)).trans ((hf _ _).mp hc))

/-- Compare both products one level higher and use injectivity of the positive step. -/
lemma associative (hm : Matches m) (hp : Positive (spectrum a v).obj)
    (hr : Representatives a v) (hs : Stages a v)
    {M : KuStableProductSpec.Products a v} (hf : Formula a v m M) :
    Associative a v M := by
  intro i j k x y z
  obtain ⟨g,hg⟩ := rep_exists hr i x
  obtain ⟨h,hh⟩ := rep_exists hr j y
  obtain ⟨f,hf'⟩ := rep_exists hr k z
  obtain ⟨b,hb⟩ := rep_exists hr (i+j) (M i j x y)
  obtain ⟨c,hc⟩ := rep_exists hr (j+k) (M j k y z)
  have H := lift_hom hs hb (stage_cross m hf hg hh)
  have K := lift_hom hs hc (stage_cross m hf hh hf')
  refine compare_stage hs hp (Nat.add_assoc i j k)
    (stage_cross m hf hb hf') (stage_cross m hf hg hc) ?_ ?_ (triple_eq m hm g h f)
  · rw [pairL]
    exact paired_congr m (cutL (i+j) k) H (GenLoop.Homotopic.refl f)
  · obtain ⟨d,hd⟩ := rep_exists hr (i+(j+k)) (M i (j+k) x (M j k y z))
    have L := lift_hom hs hd (stage_cross m hf hg hc)
    have A := alternate a v L _ (pairR m g c)
    exact ((up_iff a v hp (by decide : 0 < 2) _ _).mpr L).symm.trans
      (A.trans (paired_congr m (cutR i (j+k)) (GenLoop.Homotopic.refl g) K))

theorem laws : KuStableProductSpec.Laws := by
  intro a v m _ hm hp hr hs
  obtain ⟨M,hf⟩ := exists_formula m hr hs
  exact ⟨M,hf,associative m hm hp hr hs hf⟩

end IndexGeometry.TOP05.KuStableProduct
