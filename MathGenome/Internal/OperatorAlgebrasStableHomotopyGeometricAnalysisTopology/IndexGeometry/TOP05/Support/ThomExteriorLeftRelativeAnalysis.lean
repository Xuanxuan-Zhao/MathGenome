import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorLeftRelativeAnalysis

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
open BottSpaceSpec ThomFunctorSpec CellularFiltration Layers Persistent
open JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace Relative
variable {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B)
  (F : BottSystem B) (w : M.Invariance)
  (ha : defect M F w a.val.base = 0)

abbrev Rep (i : ℕ) := sl M a i ⟶ M.T a.val.base
def boundary (i : ℕ) : Rep M a i →ₗ[ℤ] Entry M a i :=
  pre (bd (layerCone M a.val.base) ⟨i⟩)

theorem boundary_step {i j : ℕ} (h : i ≤ j) (u : Rep M a j) :
    boundary M a i (suspendedStep M a h ≫ u) = pull M a h (boundary M a j u) := by
  change bd (layerCone M a.val.base) ⟨i⟩ ≫ suspendedStep M a h ≫ u = (seq M a.val).map (homOfLE h) ≫ bd (layerCone M a.val.base) ⟨j⟩ ≫ u
  rw [← Category.assoc,← slide,Category.assoc]

include ha in
theorem lift_rep {i : ℕ} {v : Values M (connectedFamily B) i}
    (hv : Lifts M F w (connectedFamily B) v) : ∃ t, boundary M a i t = v a :=
  (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i⟩)).2.1 (M.T a.val.base)).1 _).mp ((hv a).trans ha)

def admissible (i : ℕ) (t : Rep M a i) :=
  Realized M F w (connectedFamily B) a i (boundary M a i t)

include ha in
theorem representative {i : ℕ} {q : Entry M a i}
    (hq : Realized M F w (connectedFamily B) a i q) :
    ∃ t, admissible M a F w i t ∧ boundary M a i t = q := by
  obtain ⟨v,_,hv,e⟩ := hq i le_rfl
  obtain ⟨t,ht⟩ := lift_rep M a F w ha hv
  have et : boundary M a i t = q := ht.trans (by simpa [restrict] using e)
  exact ⟨t,by unfold admissible; rw [et]; exact hq,et⟩

include ha in
theorem admissible_iff {i : ℕ} (t : Rep M a i) :
    admissible M a F w i t ↔
    ∀ j (h : i ≤ j), ∃ u : Rep M a j, suspendedStep M a h ≫ u = t ∧
      ∃ v : Values M (connectedFamily B) j, Coherent M (connectedFamily B) v ∧
        Lifts M F w (connectedFamily B) v ∧ boundary M a j u = v a := by
  constructor
  · intro ht j h
    obtain ⟨v,c,l,e⟩ := ht j h
    obtain ⟨u,hu,hb⟩ := lift_boundary M a h (v a) ((l a).trans ha) (𝟙 _) t
      (by rw [Category.comp_id]; exact e.symm)
    rw [Category.comp_id] at hb
    exact ⟨u,hu,v,c,l,hb⟩
  · intro ht j h
    obtain ⟨u,rfl,v,c,l,e⟩ := ht j h
    exact ⟨v,c,l,by rw [boundary_step,e]; rfl⟩

variable (p : ∀ i, Entry M a i)
  (hp : ∀ i, Realized M F w (connectedFamily B) a i (p i))

def VanishingLifts : Prop :=
  ∀ i, ∃ v : Values M (connectedFamily B) i, Coherent M (connectedFamily B) v ∧
    Lifts M F w (connectedFamily B) v ∧ v a = 0

include ha hp in
theorem of_extension (n : ℕ)
    (ext : ∀ i ≥ n, ∀ t, admissible M a F w i t → ∃ u, admissible M a F w (i+1) u ∧
      suspendedStep M a (Nat.le_succ i) ≫ u = t) : VanishingLifts M a F w := by
  let R (i : ℕ) := {t : Rep M a i // admissible M a F w i t}
  have init (i) : Nonempty (R i) := by
    obtain ⟨t,ht,_⟩ := representative M a F w ha (hp i)
    exact ⟨⟨t,ht⟩⟩
  have next (i : ℕ) (s : R i) : ∃ u : R (i+1), n ≤ i →
      suspendedStep M a (Nat.le_succ i) ≫ u.val = s.val := by
    by_cases h : n ≤ i
    · obtain ⟨u,hu,e⟩ := ext i h s.val s.property
      exact ⟨⟨u,hu⟩,fun _ => e⟩
    · exact ⟨Classical.choice (init _),fun e => (h e).elim⟩
  choose f hf using next
  let z : ∀ i, R i := Nat.rec (Classical.choice (init 0)) f
  let q := fun i => boundary M a i (z i).val
  have stepQ (i : ℕ) (h : n ≤ i) : pull M a (Nat.le_succ i) (q (i+1)) = q i :=
    (boundary_step M a (Nat.le_succ i) (z (i+1)).val).symm.trans
      (congrArg (boundary M a i) (hf i (z i) h))
  let y := fun i => pull M a (le_max_left i n) (q (max i n))
  have zero := compatible_zero M a y (by
    intro i
    change pull M a (Nat.le_succ i) (pull M a _ _) = pull M a _ _
    rw [twice]
    by_cases h : n ≤ i
    · have eq : ∀ j k (e : i ≤ j) (d : i ≤ k), j = i+1 → k = i →
          pull M a e (q j) = pull M a d (q k) := by
        rintro j k e d rfl rfl
        simpa [pull,pre] using stepQ _ h
      exact eq _ _ _ _ (max_eq_left (by omega)) (max_eq_left h)
    · have eq : ∀ j k (e : i ≤ j) (d : i ≤ k), j = k →
          pull M a e (q j) = pull M a d (q k) := by
        rintro j k e d rfl
        rfl
      exact eq _ _ _ _ (by omega))
  intro i
  let j := max i n
  obtain ⟨v,c,l,e⟩ := (z j).property j le_rfl
  have ev : v a = q j := by simpa [restrict] using e
  exact ⟨_,restrict_coherent M _ (le_max_left i n) c,
    restrict_lifts M F w _ (le_max_left i n) l,by unfold restrict; rw [ev]; exact zero i⟩

/-- Extensions over one more skeleton which occur as restrictions of
coherent lifts at depth j. -/
def extensions (i : ℕ) (t : Rep M a i) (j : ℕ) : Set (Rep M a (i+1)) :=
  {u | suspendedStep M a (Nat.le_succ i) ≫ u = t ∧
    ∃ v : Values M (connectedFamily B) (max (i+1) j),
      Coherent M (connectedFamily B) v ∧ Lifts M F w (connectedFamily B) v ∧
      restrict M (connectedFamily B) (le_max_left (i+1) j) v a = boundary M a (i+1) u}

theorem nested (i : ℕ) (t : Rep M a i) : Antitone (extensions M a F w i t) := by
  rintro j k h u ⟨e,v,c,l,r⟩
  have f := max_le_max_left (i+1) h
  exact ⟨e,_,restrict_coherent M _ f c,restrict_lifts M F w _ f l,
    (congrFun (restrict_twice M _ _ f v) a).trans r⟩

include ha in
theorem extensions_nonempty {i : ℕ} {t : Rep M a i} (ht : admissible M a F w i t)
    (j : ℕ) : (extensions M a F w i t j).Nonempty := by
  let h := le_max_left (i+1) j
  obtain ⟨u,e,v,c,l,r⟩ := (admissible_iff M a F w ha t).mp ht _ (Nat.le_of_succ_le h)
  refine ⟨suspendedStep M a h ≫ u,?_,v,c,l,?_⟩
  · unfold suspendedStep at *
    rw [← Category.assoc,← Functor.map_comp]
    exact e
  · rw [boundary_step,r]
    rfl

include ha hp in
theorem blocked_extension (bad : ¬ VanishingLifts M a F w) (n : ℕ) :
    ∃ i ≥ n, ∃ t : Rep M a i, admissible M a F w i t ∧
      (∀ j, (extensions M a F w i t j).Nonempty) ∧
      ¬ ∃ u, ∀ j, u ∈ extensions M a F w i t j := by
  by_contra h
  apply bad
  apply of_extension M a F w ha p hp n
  intro i hi t ht
  have ex : ∃ u, ∀ j, u ∈ extensions M a F w i t j :=
    by_contra fun hn => h ⟨i,hi,t,ht,extensions_nonempty M a F w ha ht,hn⟩
  obtain ⟨u,hu⟩ := ex
  refine ⟨u,?_,(hu 0).1⟩
  intro j e
  obtain ⟨_,v,c,l,r⟩ := hu j
  exact ⟨_,restrict_coherent M _ (le_max_right _ _) c,
    restrict_lifts M F w _ (le_max_right _ _) l,
    (congrFun (restrict_twice M _ e (le_max_right _ _) v) a).trans r⟩

/-- Within the strict fiber of t, only the boundary modulo the projected
null tuples matters. -/
theorem translate {i j : ℕ} {t : Rep M a i} {u : Rep M a (i+1)}
    (hu : u ∈ extensions M a F w i t j) (r : Rep M a (i+1)) :
    r ∈ extensions M a F w i t j ↔
      suspendedStep M a (Nat.le_succ i) ≫ r = t ∧
      boundary M a (i+1) (r-u) ∈ images M a (i+1) j := by
  obtain ⟨_,v,c,l,e⟩ := hu
  rw [map_sub,images_mem]
  constructor
  · rintro ⟨hr,z,cz,lz,ez⟩
    refine ⟨hr,z-v,?_,?_,?_⟩
    · intro b d f
      simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,cz b d f,c b d f]
    · intro b
      rw [Pi.sub_apply,Preadditive.comp_sub,lz b,l b,sub_self]
    · rw [← ez,← e]
      simp only [restrict,Pi.sub_apply,Preadditive.comp_sub]
  · rintro ⟨hr,z,cz,nz,ez⟩
    refine ⟨hr,z+v,?_,?_,?_⟩
    · intro b d f
      simp only [Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add,cz b d f,c b d f]
    · intro b
      rw [Pi.add_apply,Preadditive.comp_add,nz b,l b,zero_add]
    · simp only [restrict,Pi.add_apply,Preadditive.comp_add] at ez e ⊢
      rw [ez,e,sub_add_cancel]

theorem no_zero_eventually (bad : ¬ VanishingLifts M a F w) :
    ∃ n, ∀ i ≥ n, ∀ v : Values M (connectedFamily B) i,
      Coherent M (connectedFamily B) v → Lifts M F w (connectedFamily B) v → v a ≠ 0 := by
  by_contra! h
  apply bad
  intro n
  obtain ⟨i,e,v,c,l,z⟩ := h n
  exact ⟨_,restrict_coherent M _ e c,restrict_lifts M F w _ e l,
    by simp [restrict,z]⟩

include ha hp in
theorem missing_extension (bad : ¬ VanishingLifts M a F w) (m : ℕ) :
    ∃ i ≥ m, ∃ t : Rep M a i, admissible M a F w i t ∧ boundary M a i t ≠ 0 ∧
      ∃ u : ℕ → Rep M a (i+1),
        (∀ j, u j ∈ extensions M a F w i t j) ∧
        (∀ j k, j ≤ k → boundary M a (i+1) (u k - u j) ∈ images M a (i+1) j) ∧
        ¬ ∃ r : Rep M a (i+1), suspendedStep M a (Nat.le_succ i) ≫ r = t ∧
          ∀ j, boundary M a (i+1) (r - u j) ∈ images M a (i+1) j := by
  obtain ⟨n,hn⟩ := no_zero_eventually M a F w bad
  obtain ⟨i,hi,t,ht,ex,miss⟩ := blocked_extension M a F w ha p hp bad (max m n)
  obtain ⟨v,c,l,e⟩ := ht i le_rfl
  have ne : boundary M a i t ≠ 0 := by
    rw [← e]
    simpa [restrict] using hn i (by omega) v c l
  choose u hu using ex
  refine ⟨i,by omega,t,ht,ne,u,hu,fun j k h =>
    ((translate M a F w (hu j) (u k)).mp (nested M a F w i t h (hu k))).2,?_⟩
  rintro ⟨r,hr,lim⟩
  exact miss ⟨r,fun j => (translate M a F w (hu j) r).mpr ⟨hr,lim j⟩⟩

/-- A single character separating the two kinds of representatives at
every sufficiently large depth. -/
def Separates (i j : ℕ) (χ : Rep M a i →+ AddCircle (1 : ℚ)) (c : AddCircle (1 : ℚ)) :=
  ∀ k (h : i ≤ k), j ≤ k → ∀ v : Values M (connectedFamily B) k,
    Coherent M (connectedFamily B) v → ∀ u : Rep M a k, boundary M a k u = v a →
      (Null M (connectedFamily B) v → χ (suspendedStep M a h ≫ u) = 0) ∧
      (Lifts M F w (connectedFamily B) v → χ (suspendedStep M a h ≫ u) = c)

include hp in
theorem separator (bad : ¬ VanishingLifts M a F w) :
    ∃ i j, i ≤ j ∧ ∃ χ c, c ≠ 0 ∧ Separates M a F w i j χ c := by
  have fail : ¬ Solvable M a p := fun s => bad ((invisible_iff M a F w).mp
    ((solvable_iff_invisible M a p F w hp).mp s))
  obtain ⟨i,j,e,ψ,ne,_⟩ := nonmeasurable_test M a p F w hp fail
  let φ := (show (Entry M a i ⧸ images M a i j) →+ AddCircle (1 : ℚ) from ψ).comp
    (images M a i j).mkQ.toAddMonoidHom
  have kill (k : ℕ) (h : i ≤ k) (f : j ≤ k) (v : Values M (connectedFamily B) k)
      (c : Coherent M (connectedFamily B) v) (n : Null M (connectedFamily B) v) :
      φ (restrict M (connectedFamily B) h v a) = 0 := by
    have mem : restrict M (connectedFamily B) h v a ∈ images M a i j := (images_mem_of_le M e).mpr (projected_mono M (connectedFamily B) a e f
      ⟨v,c,n,rfl⟩)
    change ψ ((images M a i j).mkQ _) = 0
    rw [show (images M a i j).mkQ (restrict M (connectedFamily B) h v a) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr mem,map_zero]
  refine ⟨i,j,e,φ.comp (boundary M a i).toAddMonoidHom,φ (p i),ne,?_⟩
  intro k h f v c u hu
  change (Null _ _ _ → φ (boundary M a i _) = 0) ∧
    (Lifts _ _ _ _ _ → φ (boundary M a i _) = φ (p i))
  rw [boundary_step,hu]
  refine ⟨kill k h f v c,fun l => ?_⟩
  obtain ⟨z,cz,lz,ez⟩ := hp i k h
  have zero := kill k h f (v-z) (by
    intro b d g
    simp only [Pi.sub_apply,Preadditive.sub_comp,Preadditive.comp_sub,c b d g,cz b d g])
    (by intro b; rw [Pi.sub_apply,Preadditive.comp_sub,l b,lz b,sub_self])
  simp only [restrict,Pi.sub_apply,Preadditive.comp_sub,map_sub,sub_eq_zero] at zero
  rw [← ez]
  exact zero

include ha in
theorem excludes_separator (ok : VanishingLifts M a F w)
    {i j : ℕ} {χ c} (hs : Separates M a F w i j χ c) : c = 0 := by
  obtain ⟨v,hv,l,z⟩ := ok (max i j)
  obtain ⟨u,e⟩ := lift_rep M a F w ha l
  have hz := (hs _ (le_max_left _ _) (le_max_right _ _) v hv u e).2 l
  have cz : Coherent M (connectedFamily B) (0 : Values M (connectedFamily B) (max i j)) :=
    by intro b d g; simp
  exact hz.symm.trans ((hs _ (le_max_left _ _) (le_max_right _ _) 0 cz u
    (e.trans z)).1 (by intro b; simp))

include ha hp in
theorem lifts_iff :
    VanishingLifts M a F w ↔ ∀ i j, i ≤ j → ∀ χ c, Separates M a F w i j χ c → c = 0 := by
  constructor
  · exact fun ok _ _ _ _ _ hs => excludes_separator M a F w ha ok hs
  · intro h
    by_contra bad
    obtain ⟨i,j,e,χ,c,ne,hs⟩ := separator M a F w p hp bad
    exact ne (h i j e χ c hs)

theorem kills_global {i j : ℕ} {χ c} (hs : Separates M a F w i j χ c)
    (g : _ ⟶ M.T a.val.base) (t : Rep M a i)
    (e : suspendedInclusion M a i ≫ g = t) : χ t = 0 := by
  let k := max i j
  have h : i ≤ k := le_max_left _ _
  have z : Coherent M (connectedFamily B) (0 : Values M (connectedFamily B) k) :=
    by intro b d f; simp
  have hz : boundary M a k (suspendedInclusion M a k ≫ g) = 0 :=
    (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨k⟩)).2.2 (M.T a.val.base)).1 _).mpr ⟨g,rfl⟩
  have eq : suspendedStep M a h ≫ suspendedInclusion M a k = suspendedInclusion M a i :=
    ((JointGeometry.StableModels.SuspensionGeometry.Specs.suspensionFunctor ⋙ L).mapCocone
      (layerCone M a.val.base)).w _
  have r := (hs k h (le_max_right _ _) 0 z _ hz).1 (by intro b; simp)
  rw [← Category.assoc,eq,e] at r
  exact r


/-- The entire family of naturality discrepancies, including all endomorphisms. -/
abbrev Edges (i : ℕ) :=
  ∀ (b c : Vertex B), Arrow b.val c.val → ((seq M b.val).obj i ⟶ M.T c.val.base)

def discrepancies (i : ℕ) : Values M (connectedFamily B) i →ₗ[ℤ] Edges M i where
  toFun x b c u := gap M (connectedFamily B) x (b := b) (c := c) u
  map_add' := by
    intro x y
    funext b c u
    simp only [gap,Pi.add_apply,Preadditive.add_comp,Preadditive.comp_add]
    abel
  map_smul' := by
    intro n x
    funext b c u
    simp only [gap,Pi.smul_apply,RingHom.id_apply,Preadditive.zsmul_comp,
      Preadditive.comp_zsmul,smul_sub]

theorem discrepancies_zero {i : ℕ} (x : Values M (connectedFamily B) i) :
    discrepancies M i x = 0 ↔ Coherent M (connectedFamily B) x := by
  constructor
  · intro h b c u
    exact sub_eq_zero.mp (congrFun (congrFun (congrFun h b) c) u)
  · intro h
    funext b c u
    exact sub_eq_zero.mpr (h b c u)

def edgePull {i j : ℕ} (h : i ≤ j) : Edges M j →ₗ[ℤ] Edges M i where
  toFun d b c u := (seq M b.val).map (homOfLE h) ≫ d b c u
  map_add' := by
    intro x y
    funext b c u
    simp only [Pi.add_apply,Preadditive.comp_add]
  map_smul' := by
    intro n x
    funext b c u
    simp only [Pi.smul_apply,RingHom.id_apply,Preadditive.comp_zsmul]

theorem discrepancies_pull {i j : ℕ} (h : i ≤ j) (x : Values M (connectedFamily B) j) :
    discrepancies M i (restrict M (connectedFamily B) h x) =
      edgePull M h (discrepancies M j x) := by
  funext b c u
  exact gap_restrict M (connectedFamily B) h x (b := b) (c := c) u

/-- All corrections which leave the chosen entry zero. No naturality is
imposed on the correcting family itself. -/
def corrections (i : ℕ) : Submodule ℤ (Edges M i) where
  carrier := {d | ∃ x : Values M (connectedFamily B) i, Null M (connectedFamily B) x ∧
    x a = 0 ∧ discrepancies M i x = d}
  zero_mem' := ⟨0,by intro b; simp,rfl,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,ex,rfl⟩ ⟨y,hy,ey,rfl⟩
    exact ⟨x+y,fun b => by rw [Pi.add_apply,Preadditive.comp_add,hx b,hy b,zero_add],
      by rw [Pi.add_apply,ex,ey,zero_add],map_add _ _ _⟩
  smul_mem' := by
    rintro n _ ⟨x,hx,ex,rfl⟩
    exact ⟨n • x,fun b => by rw [Pi.smul_apply,Preadditive.comp_zsmul,hx b,smul_zero],
      by rw [Pi.smul_apply,ex,smul_zero],map_smul _ _ _⟩

theorem corrections_pull {i j : ℕ} (h : i ≤ j) {d : Edges M j}
    (hd : d ∈ corrections M a j) : edgePull M h d ∈ corrections M a i := by
  obtain ⟨x,hx,ex,rfl⟩ := hd
  exact ⟨_,restrict_null M _ h hx,by simp [restrict,ex],discrepancies_pull M h x⟩

/-- The defect is zero at a, so erasing that entry retains the lifting equations. -/
def erase {i : ℕ} (x : Values M (connectedFamily B) i) : Values M (connectedFamily B) i := by
  classical
  exact fun b => if b = a then 0 else x b

@[simp] theorem erase_at {i : ℕ} (x : Values M (connectedFamily B) i) : erase M a x a = 0 := by
  simp [erase]

include ha in
theorem erase_lifts {i : ℕ} {x : Values M (connectedFamily B) i}
    (l : Lifts M F w (connectedFamily B) x) :
    Lifts M F w (connectedFamily B) (erase M a x) := by
  intro b
  by_cases e : b = a
  · subst b
    rw [erase_at,Limits.comp_zero]
    exact ha.symm
  · simpa [erase,e] using l b

theorem same_class {i : ℕ} {x y : Values M (connectedFamily B) i}
    (lx : Lifts M F w (connectedFamily B) x) (ly : Lifts M F w (connectedFamily B) y)
    (e : x a = y a) :
    discrepancies M i x - discrepancies M i y ∈ corrections M a i :=
  ⟨x-y,fun b => by rw [Pi.sub_apply,Preadditive.comp_sub,lx b,ly b,sub_self],
    sub_eq_zero.mpr e,map_sub _ _ _⟩

theorem correctable_iff {i : ℕ} {x : Values M (connectedFamily B) i}
    (lx : Lifts M F w (connectedFamily B) x) (e : x a = 0) :
    discrepancies M i x ∈ corrections M a i ↔
    ∃ y : Values M (connectedFamily B) i, Coherent M (connectedFamily B) y ∧
      Lifts M F w (connectedFamily B) y ∧ y a = 0 := by
  constructor
  · rintro ⟨v,n,z,h⟩
    exact ⟨x-v,(discrepancies_zero M _).mp (by rw [map_sub,h,sub_self]),
      fun b => by rw [Pi.sub_apply,Preadditive.comp_sub,lx b,n b,sub_zero],
      by rw [Pi.sub_apply,e,z,sub_zero]⟩
  · rintro ⟨y,c,l,z⟩
    have h := same_class M a F w lx l (e.trans z.symm)
    rwa [(discrepancies_zero M _).mpr c,sub_zero] at h

theorem erase_pull {i j : ℕ} (h : i ≤ j) (x : Values M (connectedFamily B) j) :
    restrict M (connectedFamily B) h (erase M a x) =
      erase M a (restrict M (connectedFamily B) h x) := by
  funext b
  by_cases e : b = a <;> simp [restrict,erase,e]

theorem erase_eq {i : ℕ} {x y : Values M (connectedFamily B) i}
    (cx : Coherent M (connectedFamily B) x) (cy : Coherent M (connectedFamily B) y)
    (e : x a = y a) :
    discrepancies M i (erase M a x) = discrepancies M i (erase M a y) := by
  have eq : erase M a x - erase M a y = x-y := by
    funext b
    by_cases h : b = a
    · subst b
      simp [e]
    · simp [erase,h]
  apply sub_eq_zero.mp
  rw [← map_sub,eq,map_sub,(discrepancies_zero M _).mpr cx,(discrepancies_zero M _).mpr cy,sub_self]

def Supported {i : ℕ} (d : Edges M i) : Prop :=
  ∀ b c, (b = a ↔ c = a) → ∀ u, d b c u = 0

theorem supported_erase {i : ℕ} {x : Values M (connectedFamily B) i}
    (cx : Coherent M (connectedFamily B) x) :
    Supported M a (discrepancies M i (erase M a x)) := by
  intro b c h u
  change gap M (connectedFamily B) (erase M a x) (b := b) (c := c) u = 0
  unfold gap
  by_cases e : b = a
  · simp [erase,e,h.mp e]
  · simp only [erase,if_neg e,if_neg (mt h.mpr e)]
    exact sub_eq_zero.mpr (cx b c u)

/-- At every depth, the *same* discrepancy at i is the restriction of a
discrepancy supported on arrows entering or leaving a. -/
def Occurs (i : ℕ) (d : Edges M i) : Prop :=
  ∀ j (h : i ≤ j), ∃ x : Values M (connectedFamily B) j,
    Coherent M (connectedFamily B) x ∧ Lifts M F w (connectedFamily B) x ∧
    edgePull M h (discrepancies M j (erase M a x)) = d

include hp in
theorem occurs (i : ℕ) : ∃ d, Occurs M a F w i d := by
  obtain ⟨y,cy,ly,ey⟩ := hp i i le_rfl
  have e : y a = p i := by simpa [restrict] using ey
  refine ⟨discrepancies M i (erase M a y),?_⟩
  intro j h
  obtain ⟨x,c,l,r⟩ := hp i j h
  refine ⟨x,c,l,?_⟩
  rw [← discrepancies_pull,erase_pull]
  exact erase_eq M a (restrict_coherent M _ h c) cy (r.trans e.symm)

theorem occurs_phantom {i : ℕ} {d : Edges M i} (hd : Occurs M a F w i d)
    (b c : Vertex B) (u : Arrow b.val c.val) (A : H) (hc : CompactSpec.Compact A)
    (g : A ⟶ (seq M b.val).obj i) : g ≫ d b c u = 0 := by
  obtain ⟨j,h,e⟩ := compact_dies M b i A hc g
  obtain ⟨x,_,_,rfl⟩ := hd j h
  change g ≫ (seq M b.val).map (homOfLE h) ≫ _ = 0
  rw [← Category.assoc,e,Limits.zero_comp]

theorem occurs_supported {i : ℕ} {d : Edges M i} (hd : Occurs M a F w i d) :
    Supported M a d := by
  obtain ⟨x,c,_,rfl⟩ := hd i le_rfl
  intro b t h u
  change (seq M b.val).map _ ≫ discrepancies M i (erase M a x) b t u = _
  rw [supported_erase M a c b t h u,Limits.comp_zero]

include ha in
theorem occurs_lift {i : ℕ} {d : Edges M i} (hd : Occurs M a F w i d) :
    ∃ x : Values M (connectedFamily B) i,
      Lifts M F w (connectedFamily B) x ∧ x a = 0 ∧ discrepancies M i x = d := by
  obtain ⟨x,_,l,rfl⟩ := hd i le_rfl
  refine ⟨_,restrict_lifts M F w _ (le_refl i) (erase_lifts M a F w ha l),?_,
    discrepancies_pull M _ _⟩
  simp [restrict]

/-- A character of the full product over arrows. It annihilates the
discrepancies of independently chosen null entries away from a. -/
def Detects (i : ℕ) (φ : CharacterModule (Edges M i)) (r : AddCircle (1 : ℚ)) :=
  (∀ d ∈ corrections M a i, φ d = 0) ∧
  ∀ j (h : i ≤ j) (x : Values M (connectedFamily B) j),
    Lifts M F w (connectedFamily B) x → x a = 0 →
    φ (edgePull M h (discrepancies M j x)) = r

include ha hp in
theorem detects_of_failure (bad : ¬ VanishingLifts M a F w) :
    ∃ i, ∃ φ : CharacterModule (Edges M i), ∃ r, r ≠ 0 ∧ Detects M a F w i φ r := by
  obtain ⟨i,hi⟩ := not_forall.mp bad
  obtain ⟨d,hd⟩ := occurs M a F w p hp i
  obtain ⟨x,l,z,rfl⟩ := occurs_lift M a F w ha hd
  let Q := (corrections M a i).mkQ
  have ne : Q (discrepancies M i x) ≠ 0 := fun e =>
    hi ((correctable_iff M a F w l z).mp ((Submodule.Quotient.mk_eq_zero _).mp e))
  obtain ⟨χ,hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ne
  let φ := (show _ →+ AddCircle (1 : ℚ) from χ).comp Q.toAddMonoidHom
  refine ⟨i,φ,_,hχ,?_,?_⟩
  · intro d h
    change χ (Q d) = 0
    rw [show Q d = 0 from (Submodule.Quotient.mk_eq_zero _).mpr h,map_zero]
  · intro j h y ly ey
    rw [← discrepancies_pull]
    exact congrArg (fun v => χ v) ((Submodule.Quotient.eq _).mpr (same_class M a F w
      (restrict_lifts M F w _ h ly) l (by simp [restrict,ey,z])))

theorem detects_occurs {i : ℕ} {φ : CharacterModule (Edges M i)} {r}
    (hφ : Detects M a F w i φ r) (h : defect M F w a.val.base = 0)
    {d : Edges M i} (hd : Occurs M a F w i d) : φ d = r := by
  obtain ⟨x,_,l,rfl⟩ := hd i le_rfl
  exact hφ.2 i le_rfl _ (erase_lifts M a F w h l) (erase_at M a x)

theorem detects_zero {i : ℕ} {φ : CharacterModule (Edges M i)} {r}
    (hφ : Detects M a F w i φ r) (ok : VanishingLifts M a F w) : r = 0 := by
  obtain ⟨v,c,l,z⟩ := ok i
  have eq := hφ.2 i le_rfl v l z
  rw [(discrepancies_zero M _).mpr c,map_zero,map_zero] at eq
  exact eq.symm

/-- Each choice of a region on which the defect is zero gives the same
character value, even when all arrows internal to that region are omitted. -/
theorem detects_cut {i : ℕ} {φ : CharacterModule (Edges M i)} {r}
    (hφ : Detects M a F w i φ r) (S : Set (Vertex B)) (haS : a ∈ S)
    (hs : ∀ b ∈ S, defect M F w b.val.base = 0)
    {j : ℕ} (h : i ≤ j) {x : Values M (connectedFamily B) j}
    (cx : Coherent M (connectedFamily B) x) (lx : Lifts M F w (connectedFamily B) x) :
    ∃ d : Edges M i, φ d = r ∧
      (∀ b c, (b ∈ S ↔ c ∈ S) → ∀ u, d b c u = 0) ∧
      ∀ b c (u : Arrow (connectedFamily B b) (connectedFamily B c)), x b ≫ M.arrow u.mor = 0 → d b c u = 0 := by
  classical
  let y : Values M (connectedFamily B) j := fun b => if b ∈ S then 0 else x b
  have ly : Lifts M F w (connectedFamily B) y := by
    intro b
    by_cases hb : b ∈ S
    · simp only [y,if_pos hb,Limits.comp_zero]
      exact (hs b hb).symm
    · simpa [y,hb] using lx b
  refine ⟨_,hφ.2 j h y ly (by simp [y,haS]),?_,?_⟩
  · intro b c e u
    change (seq M b.val).map _ ≫ gap M (connectedFamily B) y (b := b) (c := c) u = 0
    by_cases hb : b ∈ S
    · simp [gap,y,hb,e.mp hb]
    · simp only [gap,y,if_neg hb,if_neg (mt e.mpr hb),cx b c u,sub_self,Limits.comp_zero]
  · intro b c u he
    change (seq M b.val).map _ ≫ gap M (connectedFamily B) y (b := b) (c := c) u = 0
    have he' := (cx b c u).symm.trans he
    by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> simp [gap,y,hb,hc,he,he']

/-- Only a nonzero transported entry couples the two endpoints when
one masks a homogeneous tuple by a set of vertices. -/
def link (d : Tuples M) (n : ℕ) (b c : Vertex B) :=
  ∃ j ≥ n, ∃ u : Arrow (connectedFamily B b) (connectedFamily B c),
    d j b ≫ M.arrow u.mor ≠ 0

def cluster (d : Tuples M) (n : ℕ) : Set (Vertex B) :=
  {b | Relation.EqvGen (link M d n) a b}

theorem cluster_anti (d : Tuples M) : Antitone (cluster M a d) := by
  intro n k h
  have sub : link M d k ≤ link M d n := by
    rintro b c ⟨j,e,u,r⟩
    exact ⟨j,h.trans e,u,r⟩
  exact fun b hb => Relation.EqvGen.mono sub a b hb

theorem cluster_link (d : Tuples M) (n : ℕ) {b c : Vertex B}
    (e : link M d n b c) : b ∈ cluster M a d n ↔ c ∈ cluster M a d n := by
  have r := Relation.EqvGen.rel b c e
  exact ⟨fun h => Relation.EqvGen.trans _ _ _ h r,
    fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ r)⟩

def localPart (d : Tuples M) : Tuples M := by
  classical
  exact fun n b => if b ∈ cluster M a d n then d n b else 0

theorem local_homogeneous {d : Tuples M} (hd : Homogeneous M d) :
    Homogeneous M (localPart M a d) := by
  constructor
  · intro n b c u
    have eq := hd.1 n b c u
    by_cases e : d n b ≫ M.arrow u.mor = 0
    · have z := eq.symm.trans e
      by_cases hb : b ∈ cluster M a d n <;> by_cases hc : c ∈ cluster M a d n <;>
        simp [localPart,hb,hc,e,z]
    · have iff := cluster_link M a d n (b := b) (c := c) ⟨n,le_rfl,u,e⟩
      by_cases hb : b ∈ cluster M a d n
      · simpa only [localPart,if_pos hb,if_pos (iff.mp hb)] using eq
      · simp [localPart,hb,mt iff.mpr hb]
  · intro n b
    by_cases e : b ∈ cluster M a d n
    · simpa only [localPart,if_pos e] using hd.2 n b
    · simp [localPart,e]

theorem value_matches {d e : Tuples M} (h : ∀ i, d i a = e i a) :
    value M d a = value M e a := by
  have eq := sum_unique M a (fun i => total M d i a) (fun i => total M e i a)
    (fun i => (congrFun (congrFun (diff_total M d) i) a).trans
      ((h i).trans (congrFun (congrFun (diff_total M e) i) a).symm))
  unfold value
  rw [eq 0]

/-- At an excluded vertex the truncated sequence has finite support.
The truncation bound may depend on that vertex. -/
theorem local_outside {d : Tuples M} (hd : Homogeneous M d)
    (b : Vertex B) (n : ℕ) (h : b ∉ cluster M a d n) :
    value M (localPart M a d) b = 0 := by
  let t := localPart M a d
  let e : Tuples M := fun i => if i < n then t i else 0
  have ht := local_homogeneous M a hd
  have he : Homogeneous M e := by
    constructor
    · intro i
      by_cases hi : i < n
      · simpa only [e,if_pos hi] using ht.1 i
      · intro b c u
        simp [e,hi]
    · intro i
      by_cases hi : i < n
      · simpa only [e,if_pos hi] using ht.2 i
      · intro b
        simp [e,hi]
  have hz : Homogeneous M 0 := ⟨by intro i b c u; simp,by intro i b; simp⟩
  have v : value M e = value M 0 := value_tail M e 0 he hz n (by
    intro i hi
    simp [e,not_lt.mpr hi])
  have zz : value M 0 = 0 := by simpa using value_sub M e e
  refine (value_matches M b (d := t) (e := e) ?_).trans (congrFun (v.trans zz) b)
  intro i
  by_cases hi : i < n
  · simp [e,hi]
  · have out : b ∉ cluster M a d i := fun hb => h (cluster_anti M a d (le_of_not_gt hi) hb)
    simp [e,hi,t,localPart,out]

/-- Localizing the differences leaves the selected operation unchanged
modulo invisible operations. -/
theorem local_invisible {d : Tuples M} (hd : Homogeneous M d) :
    invisible M a (value M d - value M (localPart M a d)) := by
  refine ⟨d - localPart M a d,homogeneous_sub M hd (local_homogeneous M a hd),?_,value_sub M _ _⟩
  intro i
  have h : a ∈ cluster M a d i := Relation.EqvGen.refl _
  simp [localPart,h]

theorem failure_connected (bad : ¬ VanishingLifts M a F w)
    {d : Tuples M} (hd : Homogeneous M d)
    (he : value M d = fun b : Vertex B => defect M F w b.val.base) :
    ∃ b : Vertex B, defect M F w b.val.base ≠ 0 ∧ ∀ n, b ∈ cluster M a d n := by
  by_contra! h
  have hz : value M (localPart M a d) = 0 := by
    funext b
    by_cases hb : ∀ n, b ∈ cluster M a d n
    · have zero : defect M F w b.val.base = 0 :=
        by_contra fun ne => (h b ne).elim fun n hn => hn (hb n)
      exact (value_matches M b (d := localPart M a d) (e := d)
        (fun i => by simp [localPart,hb i])).trans ((congrFun he b).trans zero)
    · obtain ⟨n,hn⟩ := not_forall.mp hb
      exact local_outside M a hd b n hn
  have inv := local_invisible M a hd
  rw [hz,sub_zero,he] at inv
  exact bad ((invisible_iff M a F w).mp inv)


/-- Masks may change with the stage. Each vertex eventually settles, and
only zero-defect vertices may eventually be deleted. -/
structure Mask (a : Vertex B) where
  keep : ℕ → Vertex B → Prop
  removed : ∀ n, ¬ keep n a
  settles : ∀ b : Vertex B,
    (∃ m, ∀ n ≥ m, keep n b) ∨
    (defect M F w b.val.base = 0 ∧ ∃ m, ∀ n ≥ m, ¬ keep n b)

def masked (S : Mask M F w a) (d : Tuples M) : Tuples M := by
  classical
  exact fun i b => if S.keep i b then d i b else 0

theorem null_at (x : Tuples M) (hx : ∀ i, Null M (connectedFamily B) (x i)) (k : ℕ) :
    inc (layerCone M a.val.base) ⟨k⟩ ≫ total M x k a = value M x a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hz := hx k a
    rw [← diff_total M x,diff,Pi.sub_apply,Preadditive.comp_sub,restrict,
      ← Category.assoc,seq_inc,sub_eq_zero] at hz
    exact hz.symm.trans ih

/-- Equality on the tail at a single vertex suffices even for families
that fail naturality. -/
theorem vertex_tail {d e : Tuples M} (hd : ∀ i, Null M (connectedFamily B) (d i))
    (he : ∀ i, Null M (connectedFamily B) (e i))
    (n : ℕ) (h : ∀ i ≥ n, d i a = e i a) : value M d a = value M e a := by
  let v : Tuples M := fun i => if i < n then d i else e i
  have ev : value M d a = value M v a := by
    apply value_matches
    intro i
    by_cases hi : i < n
    · simp [v,hi]
    · simp [v,hi,h i (not_lt.mp hi)]
  rw [ev,← null_at M a v (by
    intro i
    by_cases hi : i < n
    · simpa only [v,if_pos hi] using hd i
    · simpa only [v,if_neg hi] using he i) n,← null_at M a e he n,
    tail_eq M v e n (by intro i hi; simp [v,not_lt.mpr hi])]

theorem masked_null (S : Mask M F w a) {d : Tuples M} (hd : Homogeneous M d)
    (x : ℕ → ℤ) (i : ℕ) :
    Null M (connectedFamily B) (weight M (masked M a F w S d) x i) := by
  intro b
  rw [weight,Pi.smul_apply,Preadditive.comp_zsmul]
  by_cases h : S.keep i b
  · simp only [masked,if_pos h,hd.2 i b,smul_zero]
  · simp [masked,h]

theorem masked_total_at (S : Mask M F w a) (d : Tuples M) (x : ℕ → ℤ) (i : ℕ) :
    total M (weight M (masked M a F w S d) x) i a = 0 :=
  total_zero_at M a _ (by intro n; simp [weight,masked,S.removed n]) i

theorem masked_value (S : Mask M F w a) {d : Tuples M} (hd : Homogeneous M d)
    (ev : value M d = fun b : Vertex B => defect M F w b.val.base) :
    value M (masked M a F w S d) = value M d := by
  have hn (i) : Null M (connectedFamily B) (masked M a F w S d i) := by
    simpa [weight] using masked_null M a F w S hd (fun _ => 1) i
  funext b
  rcases S.settles b with ⟨m,hm⟩ | ⟨hz,m,hm⟩
  · exact vertex_tail M b hn hd.2 m (fun i hi => by simp [masked,hm i hi])
  · have z : value M 0 = 0 := by simpa using value_sub M d d
    have e := vertex_tail M b hn (e := 0) (by intro i c; simp) m
      (fun i hi => by simp [masked,hm i hi])
    exact e.trans ((congrFun z b).trans ((congrFun ev b).trans hz).symm)

open TopologicalSpace
def cutTest (S : Mask M F w a) (d : Tuples M) (i : ℕ) (φ : CharacterModule (Edges M i)) :
    (ℕ → ℤ) →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.ofMapSub
    (fun x => φ (discrepancies M i (total M (weight M (masked M a F w S d) x) i))) (by
      intro x y
      have e : weight M (masked M a F w S d) (x-y) =
          weight M (masked M a F w S d) x - weight M (masked M a F w S d) y := by
        funext k
        simp only [weight,Pi.sub_apply,sub_smul]
      rw [e,total_sub,Pi.sub_apply,map_sub,map_sub])

theorem cut_irregular {i : ℕ} {φ : CharacterModule (Edges M i)} {r}
    (hφ : Detects M a F w i φ r) (ne : r ≠ 0)
    (S : Mask M F w a) {d : Tuples M} (hd : Homogeneous M d)
    (ev : value M d = fun b : Vertex B => defect M F w b.val.base) :
    ¬ BaireMeasurableSet {x | cutTest M a F w S d i φ x = 0} := by
  intro reg
  have : Countable (AddCircle (1 : ℚ)) :=
    Function.Surjective.countable (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)))
  let t := fun c => weight M (masked M a F w S d) c
  let z := fun c => total M (t c) i
  have hz (c) : z c a = 0 := masked_total_at M a F w S d c i
  have hv (c) (b : Vertex B) :
      inc (layerCone M b.val.base) ⟨i⟩ ≫ z c b = value M (t c) b :=
    null_at M b (t c) (masked_null M a F w S hd c) i
  have eq := tail_character_zero (cutTest M a F w S d i φ) (by
    intro x y n h
    have m : discrepancies M i (z x - z y) ∈ corrections M a i := by
      refine ⟨_,?_,?_,rfl⟩
      · intro b
        rw [Pi.sub_apply,Preadditive.comp_sub,sub_eq_zero]
        exact (hv x b).trans ((vertex_tail M b (masked_null M a F w S hd x)
          (masked_null M a F w S hd y) n (fun k hk => by simp [weight,h k hk])).trans
            (hv y b).symm)
      · rw [Pi.sub_apply,hz,hz,sub_zero]
    have zero := hφ.1 _ m
    rw [map_sub,map_sub,sub_eq_zero] at zero
    exact zero) reg (fun _ => 1)
  let one : ℕ → ℤ := fun _ => 1
  have l : Lifts M F w (connectedFamily B) (z one) := by
    intro b
    have e : t one = masked M a F w S d := by funext k; simp [t,weight,one]
    exact (hv one b).trans (congrFun ((congrArg (value M) e).trans
      ((masked_value M a F w S hd ev).trans ev)) b)
  have v := hφ.2 i le_rfl _ l (hz one)
  have id : edgePull M (le_refl i) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    funext b c u
    change (seq M b.val).map (homOfLE (le_refl i)) ≫ y b c u = y b c u
    simp
  rw [id,LinearMap.id_apply] at v
  exact ne (v.symm.trans eq)

include ha hp in
theorem failure_all_masks (bad : ¬ VanishingLifts M a F w) :
    ∃ i, ∃ φ : CharacterModule (Edges M i),
      ∀ (S : Mask M F w a) (d : Tuples M), Homogeneous M d →
        value M d = (fun b : Vertex B => defect M F w b.val.base) →
        ¬ BaireMeasurableSet {x | cutTest M a F w S d i φ x = 0} := by
  obtain ⟨i,φ,r,ne,hφ⟩ := detects_of_failure M a F w ha p hp bad
  exact ⟨i,φ,fun S _ hd ev => cut_irregular M a F w hφ ne S hd ev⟩


/- Only one choice per arrow character is needed. In the forward
direction a single choice works simultaneously and has zero test. -/
include ha hp in
theorem lifts_iff_regular :
    VanishingLifts M a F w ↔
      ∀ i, ∀ φ : CharacterModule (Edges M i),
        ∃ (S : Mask M F w a) (d : Tuples M), Homogeneous M d ∧
          value M d = (fun b : Vertex B => defect M F w b.val.base) ∧
          BaireMeasurableSet {x | cutTest M a F w S d i φ x = 0} := by
  constructor
  · intro ok i φ
    obtain ⟨d,hd,z,ev⟩ := (invisible_iff M a F w).mpr ok
    let S : Mask M F w a :=
      ⟨fun _ b => b ≠ a,fun _ h => h rfl,fun b => by
        by_cases e : b = a
        · subst b
          exact Or.inr ⟨ha,0,fun _ _ h => h rfl⟩
        · exact Or.inl ⟨0,fun _ _ => e⟩⟩
    have eq : masked M a F w S d = d := by
      funext k b
      by_cases h : b = a
      · subst b
        simp [masked,S,z]
      · simp [masked,S,h]
    have zero (x : ℕ → ℤ) : cutTest M a F w S d i φ x = 0 := by
      change φ (discrepancies M i (total M (weight M (masked M a F w S d) x) i)) = 0
      have h : Persistent.Natural M (weight M d x) := by
        intro k b c u
        simp only [weight,Pi.smul_apply,Preadditive.zsmul_comp,Preadditive.comp_zsmul,hd.1 k b c u]
      rw [eq,(discrepancies_zero M _).mpr (natural_total M _ h i),map_zero]
    refine ⟨S,d,hd,ev,?_⟩
    simp only [zero,Set.ofPred_true]
    exact isOpen_univ.baireMeasurableSet
  · intro reg
    by_contra bad
    obtain ⟨i,φ,hφ⟩ := failure_all_masks M a F w ha p hp bad
    obtain ⟨S,d,hd,ev,h⟩ := reg i φ
    exact hφ S d hd ev h

end Relative

namespace Double
open JointGeometry.StableExcision.Specs JointGeometry.StableModels.Specs
open scoped unitInterval
set_option maxHeartbeats 1200000

section
variable {A U V W : BasedSpace.{0}} {f : BasedMap A U} {l r : BasedMap U W}
  {m : I → BasedMap A W}

/-- Move the second copy into its cone. The middle interval is traversed
only as far as the current homotopy parameter. -/
theorem Paste.slideRight (hp : Paste f l r m) (u v : BasedMap U V)
    (eq : ∀ x, u (f x) = v (f x)) :
    ∃ H : C(I × W,mappingCone v),
      (∀ s x, H (s,l x) = coneInclusion v (u x)) ∧
      (∀ s x, H (s,r x) = coneCylinder v (s,x)) ∧
      (∀ s t x, H (s,m t x) = coneCylinder v (min s t,f x)) ∧
      ∀ s, H (s,W.point) = (mappingCone v).point := by
  let Y := mappingCone v
  let leftPath : BasedMap U (paths Y) :=
    ⟨(show C(U × I,Y) from ⟨fun z => coneInclusion v (u z.1),
        (coneInclusion v).hom.continuous.comp (u.hom.continuous.comp continuous_fst)⟩).curry,
      ContinuousMap.ext fun t => by
        change coneInclusion v (u U.point) = Y.point
        rw [u.point_eq]; rfl⟩
  let rightPath : BasedMap U (paths Y) :=
    ⟨((coneCylinder v).comp ⟨Prod.swap,continuous_swap⟩).curry,
      ContinuousMap.ext fun s => coneCylinder_point v s⟩
  let k : C((I × A) × I,Y) := ⟨fun z => coneCylinder v (min z.2 z.1.1,f z.1.2),
    (coneCylinder v).continuous.comp ((continuous_snd.min continuous_fst.fst).prodMk
      (f.hom.continuous.comp continuous_fst.snd))⟩
  obtain ⟨g,gl,gr,gm⟩ := hp.extend (paths Y) leftPath rightPath k.curry
    (fun t => ContinuousMap.ext fun s => by
      change coneCylinder v (min s t,f A.point) = Y.point
      rw [f.point_eq,coneCylinder_point])
    (fun x => ContinuousMap.ext fun s => by
      change coneCylinder v (min s 0,f x) = coneInclusion v (u (f x))
      rw [min_eq_right (show (0 : I) ≤ s from s.property.1),coneCylinder_zero,eq])
    (fun x => ContinuousMap.ext fun s => by
      change coneCylinder v (min s 1,f x) = coneCylinder v (s,f x)
      rw [min_eq_left (show s ≤ (1 : I) from s.property.2)])
  let h := (ContinuousMap.uncurry (show C(W,C(I,Y)) from g.hom)).comp
    ⟨Prod.swap,continuous_swap⟩
  exact ⟨h,fun s x => congrArg (fun p : C(I,Y) => p s) (gl x),
    fun s x => congrArg (fun p : C(I,Y) => p s) (gr x),
    fun s t x => congrArg (fun p : C(I,Y) => p s) (gm t x),
    fun s => congrArg (fun p : C(I,Y) => p s) g.point_eq⟩
end

section
variable {A U V W : Spectrum.{0}} (f : A ⟶ U) (l r : U ⟶ W) (m : I → (A ⟶ W))
  (u v : U ⟶ V) (p : W ⟶ V)

theorem collapse_homotopy
    (hp : ∀ n, Paste (f.level n) (l.level n) (r.level n) (fun t => (m t).level n))
    (eq : f ≫ u = f ≫ v) (hl : l ≫ p = u) (hr : r ≫ p = v)
    (hm : ∀ t, m t ≫ p = f ≫ u) :
    ∃ d : W ⟶ mappingCofiber f, Nonempty (SpectrumHomotopy (p ≫ cofiberInclusion v)
      (d ≫ cofiberMap f u eq)) := by
  choose h hL hR hM hP using fun n => (hp n).slideRight (u.level n) (v.level n)
    (fun x => congrArg (fun g : A ⟶ V => g.level n x) eq)
  choose q qL qR qM using fun n => (hp n).extend (mappingCone (f.level n))
    (coneInclusion (f.level n)) (BasedMap.const _ _) (coneCylinder (f.level n))
    (coneCylinder_point _) (coneCylinder_zero _) (coneCylinder_one _)
  let d : W ⟶ mappingCofiber f := ⟨q,by
    intro n t x
    rcases (hp n).cover x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨s,y,rfl⟩
    · erw [← l.commute,qL,qL]; rfl
    · erw [← r.commute,qR,qR]
      change (mappingCofiber f |>.stage (n+1)).point =
        (mappingCofiber f).structureMap n (suspMk _ t (mappingCofiber f |>.stage n).point)
      rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq]
    · erw [← (m s).commute,qM,qM]; rfl⟩
  refine ⟨d,⟨⟨fun n => ⟨⟨h n,?_,?_⟩,?_⟩,?_⟩⟩⟩
  · intro x
    change h n (0,x) = coneInclusion (v.level n) (p.level n x)
    rcases (hp n).cover x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨t,y,rfl⟩
    · rw [hL,show p.level n (l.level n y) = u.level n y from
        congrArg (fun g : U ⟶ V => g.level n y) hl]
    · rw [hR,coneCylinder_zero,show p.level n (r.level n y) = v.level n y from
        congrArg (fun g : U ⟶ V => g.level n y) hr]
    · rw [hM,min_eq_left (show (0 : I) ≤ t from t.property.1),coneCylinder_zero]
      exact congrArg (coneInclusion (v.level n)) (congrArg (fun g : A ⟶ V => g.level n y)
        (((hm t).trans eq).symm))
  · intro x
    change h n (1,x) = (cofiberMap f u eq).level n (q n x)
    rcases (hp n).cover x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨t,y,rfl⟩
    · rw [hL,qL]; rfl
    · rw [hR,qR,coneCylinder_one]; exact ((cofiberMap f u eq).level n).point_eq.symm
    · rw [hM,qM,min_eq_right (show t ≤ (1 : I) from t.property.2)]; rfl
  · rintro s _ rfl
    exact (hP n s).trans ((p ≫ cofiberInclusion v).level n).point_eq.symm
  · intro n s t x
    change h (n+1) (s,W.structureMap n (suspMk _ t x)) =
      (mappingCofiber v).structureMap n (suspMk _ t (h n (s,x)))
    rcases (hp n).cover x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨z,y,rfl⟩
    · rw [← l.commute,hL,hL,u.commute]; rfl
    · rw [← r.commute,hR,hR]; rfl
    · rw [← (m z).commute,hM,hM,f.commute]; rfl
end

open StableConesSpec

theorem collapse_factor [Preadditive H] {A U V W : ConvenientSpectrum.{0}}
    (f : A ⟶ U) (l r : U ⟶ W) (m : I → (A ⟶ W))
    (u v : U ⟶ V) (p : W ⟶ V)
    (hp : ∀ n, Paste (f.hom.level n) (l.hom.level n) (r.hom.level n) (fun t => (m t).hom.level n))
    (eq : f ≫ u = f ≫ v) (hl : l ≫ p = u) (hr : r ≫ p = v)
    (hm : ∀ t, m t ≫ p = f ≫ u) :
    ∃ d : L.obj W ⟶ L.obj (convenientMappingCofiber f),
      L.map p ≫ L.map (convenientCofiberInclusion v) = d ≫ L.map (onCone f u eq) := by
  obtain ⟨d,⟨h⟩⟩ := collapse_homotopy f.hom l.hom r.hom (fun t => (m t).hom)
    u.hom v.hom p.hom hp (congrArg (fun z => z.hom) eq)
    (congrArg (fun z => z.hom) hl) (congrArg (fun z => z.hom) hr)
    (fun t => congrArg (fun z => z.hom) (hm t))
  let D : W ⟶ Triangles.raw f := ⟨d⟩
  let C : Triangles.raw f ⟶ Triangles.raw v :=
    ⟨cofiberMap f.hom u.hom (show f.hom ≫ u.hom = f.hom ≫ v.hom from
      congrArg (fun z => z.hom) eq)⟩
  have e : L.map (p ≫ Triangles.inc v) = L.map (D ≫ C) :=
    JointGeometry.StableModels.localized_maps_eq_of_homotopy h
  have rflC : C ≫ (Triangles.reflCone v).hom = (Triangles.reflCone f).hom ≫ onCone f u eq := by
    apply ObjectProperty.hom_ext _
    exact (onCone_fac f u eq).symm
  refine ⟨L.map (D ≫ (Triangles.reflCone f).hom),?_⟩
  rw [← L.map_comp,← L.map_comp,Category.assoc,← rflC,← Category.assoc,L.map_comp (D ≫ C),← e,
    ← L.map_comp,Category.assoc]
  rfl

variable {B : BU} (M : Realization B) [Preadditive H] (w : M.Invariance)
  (a : Vertex B) (i : ℕ)
open Interchange.Glue

include w in
theorem factor_right :
    ∃ d : M.T (vertex i a).val.base ⟶ (seq M a.val).obj i,
      L.map (convenientCofiberInclusion (M.map (into i a true).mor)) =
        d ≫ compareCopies M (a := a) (b := vertex i a) i
          (into i a false) (into i a true) (agree i a) := by
  let u := (into i a false).mor
  let v := (into i a true).mor
  let f := incl i a
  have eq : M.map f ≫ M.map u = M.map f ≫ M.map v := by
    rw [← M.compose,← M.compose]
    exact congrArg M.map (overExt fun z => agree i a z.property)
  have hm (t : I) : M.map (atTime i a t) ≫ M.map (down i a) = M.map f ≫ M.map u := by
    rw [← M.compose,← M.compose]
    exact congrArg M.map (overExt fun z =>
      (fork a.val.base.X i).project_edge (push a.val.base.X i) z t)
  obtain ⟨d,e⟩ := collapse_factor (M.map f) (M.map (left i a)) (M.map (right i a))
    (fun t => M.map (atTime i a t)) (M.map u) (M.map v) (M.map (down i a))
    (stage_paste i a M) eq (by rw [← M.compose]; rfl) (by rw [← M.compose]; rfl) hm
  have iso : IsIso (M.arrow (down i a)) := w _ (weak_collapse a.val.base.X i)
  refine ⟨inv (M.arrow (down i a)) ≫ d,?_⟩
  rw [Category.assoc]
  change _ = inv (M.arrow (down i a)) ≫ d ≫ L.map (onCone (M.map f) (M.map u) eq)
  rw [← e]
  exact (IsIso.inv_hom_id_assoc (M.arrow (down i a)) _).symm

open JointGeometry.StableModels.SuspensionGeometry.Specs

theorem self_cone_zero (U : ConvenientSpectrum.{0}) :
    𝟙 (L.obj (convenientMappingCofiber (𝟙 U))) = 0 := by
  let f := 𝟙 U
  let k := L.map (convenientCofiberInclusion f)
  let d := L.map (convenientBoundary f)
  obtain ⟨a,b,c⟩ := Triangles.exactness (inferInstance : Preadditive H) f
  have hk : L.map f ≫ k = 0 := ((a _).1 _).mpr ⟨𝟙 _,Category.comp_id _⟩
  have hd : d ≫ L.map (convenientSuspendedMap f) = 0 :=
    ((c _).1 _).mpr ⟨𝟙 _,Category.comp_id _⟩
  change d ≫ L.map (suspensionFunctor.map (𝟙 U)) = 0 at hd
  erw [suspensionFunctor.map_id,L.map_id (suspensionFunctor.obj U),Category.comp_id] at hd
  unfold f at hk
  erw [L.map_id U,Category.id_comp] at hk
  obtain ⟨t,ht⟩ := ((b _).1 (𝟙 _)).mp (show k ≫ 𝟙 _ = 0 by rw [Category.comp_id,hk])
  change d ≫ t = _ at ht
  rw [hd,Limits.zero_comp] at ht
  exact ht.symm

theorem diagonal_zero {A U V : ConvenientSpectrum.{0}}
    (f : A ⟶ U) (v : U ⟶ V) :
    L.map (onCone f v (show f ≫ v = f ≫ v from rfl)) = 0 := by
  let g := onCone f (𝟙 U) (show f ≫ 𝟙 U = f ≫ 𝟙 U from rfl)
  let j := onCone (𝟙 U) v (show 𝟙 U ≫ v = 𝟙 U ≫ v from rfl)
  have eq : g ≫ j = onCone f v (show f ≫ v = f ≫ v from rfl) := by
    unfold g j
    rw [onCone_comp]
    simp
  rw [← eq,L.map_comp,← Category.comp_id (L.map g),self_cone_zero,Limits.comp_zero,Limits.zero_comp]

theorem low_eq (z : ((layers (vertex i a).val.base).stage ⟨i⟩).X) :
    (into i a true).mor.g ((fold i a).mor.g z.val) = z.val := by
  have e := fold_skeleton a.val.base.X i i z.property
  change copy a.val.base.X i true z.val.base = z.val
  exact (touch _ _ true z.val.side e).trans (recover _ _ _)

def projectRight : (seq M (vertex i a).val).obj i ⟶ M.relative (into i a true).mor :=
  let g := (layers (vertex i a).val.base).incl ⟨i⟩
  let t := g.thenMap (fold i a).mor
  L.map (onCone (M.map t) (𝟙 _) (show M.map g ≫ 𝟙 _ = M.map t ≫ M.map (into i a true).mor by
    rw [Category.comp_id,← M.compose]
    exact congrArg M.map (overExt fun z => (low_eq a i z).symm)))

theorem projectRight_inc :
    inc (layerCone M (vertex i a).val.base) ⟨i⟩ ≫ projectRight M a i =
      L.map (convenientCofiberInclusion (M.map (into i a true).mor)) := by
  unfold inc projectRight
  dsimp only
  rw [← L.map_comp,onCone_inc,Category.id_comp]

private theorem square_congr {U V U' V' : ConvenientSpectrum.{0}}
    {f : U ⟶ V} {g : U' ⟶ V'} {r r' : U ⟶ U'} {s s' : V ⟶ V'}
    {k : f ≫ s = r ≫ g} {k' : f ≫ s' = r' ≫ g}
    (e : r = r') (l : s = s') : onCone r s k = onCone r' s' k' := by
  subst r' s'
  rfl

theorem into_project (b : Bool) :
    coneMap M (into i a b) i ≫ projectRight M a i =
    L.map (onCone (M.map (incl i a)) (M.map (into i a b).mor)
      (show M.map (incl i a) ≫ M.map (into i a b).mor =
        M.map (incl i a) ≫ M.map (into i a true).mor by
        rw [← M.compose,← M.compose]
        exact congrArg M.map (overExt fun x => touch _ _ b true x.property))) := by
  unfold coneMap induced projectRight
  dsimp only
  rw [← L.map_comp,onCone_comp]
  apply congrArg L.map
  apply square_congr
  · rw [← M.compose]
    rfl
  · exact Category.comp_id _

theorem project_left :
    coneMap M (into i a false) i ≫ projectRight M a i =
      compareCopies M (a := a) (b := vertex i a) i
        (into i a false) (into i a true) (agree i a) :=
  into_project M a i false

theorem project_right :
    coneMap M (into i a true) i ≫ projectRight M a i = 0 := by
  rw [into_project]
  exact diagonal_zero _ _

theorem cancel_null {Z : H} (z : (seq M (vertex i a).val).obj i ⟶ Z)
    (he : inc (layerCone M (vertex i a).val.base) ⟨i⟩ ≫ z = 0)
    (hr : coneMap M (into i a true) i ≫ z = 0) : z = 0 := by
  obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M (vertex i a).val.base).ι.app ⟨i⟩)).2.1 Z).1 _).mp he
  change bd (layerCone M (vertex i a).val.base) ⟨i⟩ ≫ t = z at ht
  let r := (fold i a).comp (into i a true)
  have eq : onLayer r.mor r.cell ⟨i⟩ =
      ThomFunctorSpec.Over.id ((layers (vertex i a).val.base).stage ⟨i⟩) :=
    overExt fun x => Subtype.ext (low_eq a i x)
  have e := cone_bd M (a := vertex i a) (b := vertex i a) r i
  unfold suspLayerMap at e
  erw [eq,M.identity,(suspensionFunctor ⋙ L).map_id _,Category.comp_id] at e
  have fixz : coneMap M r i ≫ z = z := by
    rw [← ht,← Category.assoc,e]
  unfold r at fixz
  rw [cone_comp,Category.assoc,hr,Limits.comp_zero] at fixz
  exact fixz.symm

include w in
theorem joint {Z : H} (y : (seq M (vertex i a).val).obj i ⟶ Z)
    (hl : coneMap M (into i a false) i ≫ y = 0)
    (hr : coneMap M (into i a true) i ≫ y = 0) : y = 0 := by
  have hv : M.arrow (into i a true).mor ≫ inc (layerCone M (vertex i a).val.base) ⟨i⟩ ≫ y = 0 := by
    rw [← Category.assoc,← cone_inc,Category.assoc,hr,Limits.comp_zero]
  obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    (M.map (into i a true).mor)).1 Z).1 _).mp hv
  change L.map (convenientCofiberInclusion (M.map (into i a true).mor)) ≫ t =
    inc (layerCone M (vertex i a).val.base) ⟨i⟩ ≫ y at ht
  have ey : y = projectRight M a i ≫ t := by
    apply sub_eq_zero.mp
    apply cancel_null M a i
    · rw [Preadditive.comp_sub,← Category.assoc,projectRight_inc,ht,sub_self]
    · rw [Preadditive.comp_sub,← Category.assoc,project_right,Limits.zero_comp,hr,sub_self]
  obtain ⟨d,hd⟩ := factor_right M w a i
  apply cancel_null M a i y _ hr
  rw [← ht,hd,Category.assoc,← project_left,Category.assoc,← ey,hl,Limits.comp_zero]

include w in
theorem coherent_zero {x : Values M (connectedFamily B) i}
    (hx : Coherent M (connectedFamily B) x) (z : x a = 0) : x (vertex i a) = 0 := by
  apply joint M w a i
  · rw [← hx a (vertex i a) (into i a false),z,Limits.zero_comp]
  · rw [← hx a (vertex i a) (into i a true),z,Limits.zero_comp]

theorem fold_cancel (b : Bool) :
    M.arrow (into i a b).mor ≫ M.arrow (fold i a).mor = 𝟙 _ := by
  rw [← arrowThen,show (into i a b).mor.thenMap (fold i a).mor =
    ThomFunctorSpec.Over.id a.val.base from overExt fun _ => rfl]
  unfold Realization.arrow
  rw [M.identity]
  exact L.map_id _

theorem defect_iff (F : BottSystem B) {x : Values M (connectedFamily B) i}
    (hx : Coherent M (connectedFamily B) x) (hl : Lifts M F w (connectedFamily B) x)
    (ha : defect M F w a.val.base = 0) :
    defect M F w (vertex i a).val.base = 0 ↔
      x a ≫ M.arrow (into i a false).mor = x a ≫ M.arrow (into i a true).mor := by
  have ea : inc (layerCone M a.val.base) ⟨i⟩ ≫ x a = 0 := (hl a).trans ha
  have eb : inc (layerCone M (vertex i a).val.base) ⟨i⟩ ≫ x (vertex i a) =
      defect M F w (vertex i a).val.base := hl _
  constructor
  · intro h
    obtain ⟨g,hg⟩ := difference_lift M (a := a) (b := vertex i a)
      (into i a false) (into i a true) (agree i a)
    rw [hx a (vertex i a) (into i a false),hx a (vertex i a) (into i a true)]
    apply sub_eq_zero.mp
    rw [← Preadditive.sub_comp,← hg,Category.assoc,eb,h,Limits.comp_zero]
  · intro h
    have e : x (vertex i a) = coneMap M (fold i a) i ≫ x a ≫ M.arrow (into i a true).mor := by
      apply sub_eq_zero.mp
      apply joint M w a i
      all_goals
        rw [Preadditive.comp_sub,← Category.assoc (coneMap _ (fold _ _) _),
          ← hx (vertex i a) a (fold i a),Category.assoc,← Category.assoc,
          ← hx a (vertex i a) (into i a _)]
        simp only [Category.assoc,← Category.assoc (M.arrow (into i a _).mor),
          fold_cancel,Category.id_comp,h,sub_self]
    rw [← eb,e,← Category.assoc,cone_inc,Category.assoc,← Category.assoc (inc _ _),
      ea,Limits.zero_comp,Limits.comp_zero]

theorem realized_defect_iff (F : BottSystem B) (p : Entry M a i)
    (hp : Realized M F w (connectedFamily B) a i p) (ha : defect M F w a.val.base = 0) :
    defect M F w (vertex i a).val.base = 0 ↔
      p ≫ M.arrow (into i a false).mor = p ≫ M.arrow (into i a true).mor := by
  obtain ⟨y,c,l,e⟩ := hp i le_rfl
  have eq : y a = p := by simpa [restrict] using e
  rw [← eq]
  exact defect_iff M w a i F c l ha

include w in
theorem coherent_zero_iff {x : Values M (connectedFamily B) i}
    (hx : Coherent M (connectedFamily B) x) : x (vertex i a) = 0 ↔ x a = 0 := by
  refine ⟨fun h => ?_,coherent_zero M w a i hx⟩
  have e := hx a (vertex i a) (into i a true)
  rw [h,Limits.comp_zero] at e
  exact (show x a ≫ M.arrow (into i a true).mor ≫ M.arrow (fold i a).mor = x a by
    rw [fold_cancel]; exact Category.comp_id (x a)).symm.trans (by rw [← Category.assoc,e,Limits.zero_comp])

theorem realized_zero_iff (F : BottSystem B) :
    Realized M F w (connectedFamily B) (vertex i a) i 0 ↔
      Realized M F w (connectedFamily B) a i 0 := by
  constructor
  · intro h j e
    obtain ⟨y,c,l,z⟩ := h j e
    exact ⟨y,c,l,(coherent_zero_iff M w a i (restrict_coherent M _ e c)).mp z⟩
  · intro h j e
    obtain ⟨y,c,l,z⟩ := h j e
    exact ⟨y,c,l,(coherent_zero_iff M w a i (restrict_coherent M _ e c)).mpr z⟩

theorem necessary (F : BottSystem B) (h : Relative.VanishingLifts M a F w) :
    defect M F w (vertex i a).val.base = 0 := by
  obtain ⟨y,c,l,z⟩ := h i
  have e : inc (layerCone M (vertex i a).val.base) ⟨i⟩ ≫ y (vertex i a) =
      defect M F w (vertex i a).val.base := l _
  rw [← e,coherent_zero M w a i c z,Limits.comp_zero]

end Double

namespace Relative
open CategoryTheory.Limits
variable {B : BU} (M : Realization B) [Preadditive H] (a : Vertex B)

/-- All local boundaries, with no simultaneous naturality condition. -/
def localKernel (i : ℕ) : Submodule ℤ (Entry M a i) :=
  LinearMap.ker (pre (inc (layerCone M a.val.base) ⟨i⟩))

theorem local_mem {i : ℕ} {q : Entry M a i} :
    q ∈ localKernel M a i ↔ inc (layerCone M a.val.base) ⟨i⟩ ≫ q = 0 :=
  LinearMap.mem_ker

theorem local_pull {i j : ℕ} (e : i ≤ j) (v : Entry M a j) :
    inc (layerCone M a.val.base) ⟨i⟩ ≫ pull M a e v =
      inc (layerCone M a.val.base) ⟨j⟩ ≫ v := by
  change _ ≫ _ ≫ v = _
  rw [← Category.assoc,seq_inc]

def deep (i : ℕ) : Submodule ℤ (Entry M a i) :=
  ⨅ (j : ℕ) (h : i ≤ j), (localKernel M a j).map (pull M a h)

theorem deep_mem {i : ℕ} {q : Entry M a i} :
    q ∈ deep M a i ↔ ∀ j (h : i ≤ j), ∃ v ∈ localKernel M a j, pull M a h v = q := by
  simp only [deep,Submodule.mem_iInf,Submodule.mem_map]

theorem deep_pull {i j : ℕ} (h : i ≤ j) {q : Entry M a j} (hq : q ∈ deep M a j) :
    pull M a h q ∈ deep M a i := by
  apply (deep_mem M a).mpr
  intro k e
  obtain ⟨v,hv,rfl⟩ := (deep_mem M a).mp hq (max j k) (le_max_left _ _)
  refine ⟨pull M a (le_max_right _ _) v,(local_mem M a).mpr ?_,?_⟩
  · rw [local_pull]
    exact (local_mem M a).mp hv
  · rw [twice,twice]

variable (F : BottSystem B) (w : M.Invariance) (p : ∀ i, Entry M a i)
  (hp : ∀ i, Realized M F w (connectedFamily B) a i (p i))
  (ha : defect M F w a.val.base = 0)

include hp ha in
theorem realized_deep (i : ℕ) : p i ∈ deep M a i := by
  apply (deep_mem M a).mpr
  intro j e
  obtain ⟨v,_,l,r⟩ := hp i j e
  exact ⟨v a,(local_mem M a).mpr ((l a).trans ha),r⟩

/- Failure forces gaps even if naturality is dropped from all the extension problems. -/
include hp ha in
theorem local_gap (bad : ¬ VanishingLifts M a F w) (m : ℕ) :
    ∃ i ≥ m, ∃ q ∈ deep M a i,
      ¬ ∃ v ∈ deep M a (i+1), pull M a (Nat.le_succ i) v = q := by
  by_contra! h₀
  obtain ⟨k,hk⟩ := no_zero_eventually M a F w bad
  let n := max m k
  have h := fun i (e : n ≤ i) => h₀ i ((le_max_left m k).trans e)
  let D (i) := ↥(deep M a i)
  have stepD (i : ℕ) (q : D i) :
      ∃ v : D (i+1), n ≤ i → pull M a (Nat.le_succ i) v.val = q.val := by
    by_cases e : n ≤ i
    · obtain ⟨v,hv,r⟩ := h i e q.val q.property
      exact ⟨⟨v,hv⟩,fun _ => r⟩
    · exact ⟨0,fun f => (e f).elim⟩
  choose f hf using stepD
  let y : ∀ i, D i := Nat.rec ⟨p 0,realized_deep M a F w p hp ha 0⟩ (fun i u =>
    if i < n then ⟨p (i+1),realized_deep M a F w p hp ha _⟩ else f i u)
  let z := fun i => pull M a (le_max_left i n) (y (max i n)).val
  have hz := compatible_zero M a z (by
    intro i
    change pull M a _ (pull M a _ _) = pull M a _ _
    rw [twice]
    by_cases h : n ≤ i
    · have eq : ∀ j k (e : i ≤ j) (d : i ≤ k), j = i+1 → k = i →
          pull M a e (y j).val = pull M a d (y k).val := by
        intro j k e d hj hk
        subst j k
        have ey : y (i+1) = f i (y i) := if_neg (not_lt.mpr h)
        rw [ey]
        simpa [pull,pre] using hf i (y i) h
      exact eq _ _ _ _ (max_eq_left (by omega)) (max_eq_left h)
    · have eq : ∀ j k (e : i ≤ j) (d : i ≤ k), j = k →
          pull M a e (y j).val = pull M a d (y k).val := by
        rintro j k e d rfl
        rfl
      exact eq _ _ _ _ (by omega))
  have yn : (y n).val = p n := by
    have aux (j : ℕ) (e : j ≤ n) : (y j).val = p j := by
      cases j with
      | zero => rfl
      | succ j =>
        have eq : y (j+1) = ⟨p (j+1),realized_deep M a F w p hp ha _⟩ := if_pos e
        rw [eq]
    exact aux n le_rfl
  have np : p n = 0 := by
    have eq : ∀ j (e : n ≤ j), j = n → pull M a e (y j).val = 0 → p n = 0 := by
      intro j e he
      subst j
      rw [yn]
      simp [pull,pre]
    exact eq _ (le_max_left n n) (max_eq_left le_rfl) (hz n)
  obtain ⟨v,c,l,e⟩ := hp n n le_rfl
  exact hk n (le_max_right _ _) v c l (by simpa [restrict,np] using e)

/-- Successive finite extensions of a deep entry fail at arbitrarily high levels. -/
theorem sparse {i : ℕ} {q : Entry M a i} (hq : q ∈ deep M a i)
    (gap : ¬ ∃ v ∈ deep M a (i+1), pull M a (Nat.le_succ i) v = q) :
    ∃ (s : ℕ → ℕ) (d : ∀ j, Entry M a j), StrictMono s ∧
      (∀ j, d j ∈ localKernel M a j) ∧ ∀ n, ∃ e : i+1 ≤ s n,
        ¬ ∃ u ∈ localKernel M a (s (n+1)), ∃ h : i+1 ≤ s (n+1),
          pull M a h u = pull M a e (d (s n)) := by
  have ex (j : ℕ) : ∃ d ∈ localKernel M a j, ∀ h : i+1 ≤ j,
      pull M a h d ∉ deep M a (i+1) := by
    by_cases h : i+1 ≤ j
    · obtain ⟨d,hd,eq⟩ := (deep_mem M a).mp hq j (Nat.le_of_succ_le h)
      exact ⟨d,hd,fun e v => gap ⟨_,v,(twice M a _ e d).trans eq⟩⟩
    · exact ⟨0,Submodule.zero_mem _,fun e => (h e).elim⟩
  choose d hd miss using ex
  have late (j : ℕ) : ∃ k > j, ∀ e : i+1 ≤ j,
      ¬ ∃ u ∈ localKernel M a k, ∃ h : i+1 ≤ k, pull M a h u = pull M a e (d j) := by
    by_cases e : i+1 ≤ j
    · have h := miss j e
      rw [deep_mem] at h
      obtain ⟨l,nl⟩ := not_forall.mp h
      obtain ⟨f,nf⟩ := not_forall.mp nl
      refine ⟨max (j+1) l,by omega,?_⟩
      rintro _ ⟨u,hu,_,eq⟩
      apply nf
      refine ⟨pull M a (le_max_right _ _) u,(local_mem M a).mpr ?_,?_⟩
      · rw [local_pull]
        exact (local_mem M a).mp hu
      · rw [twice]
        exact eq
    · exact ⟨j+1,by omega,fun f => (e f).elim⟩
  choose k hk late' using late
  let s : ℕ → ℕ := Nat.rec (i+1) (fun _ j => k j)
  have sm : StrictMono s := strictMono_nat_of_lt_succ fun n => hk (s n)
  exact ⟨s,d,sm,hd,fun n => ⟨sm.monotone (Nat.zero_le n),late' _ _⟩⟩

def encode (s : ℕ → ℕ) (x : Set ℕ) (d : ∀ j, Entry M a j) (j : ℕ) : Entry M a j := by
  classical
  exact if j ∈ s '' x then d j else 0

theorem encode_at {s : ℕ → ℕ} (sm : StrictMono s) (x : Set ℕ) (d : ∀ j, Entry M a j)
    (n : ℕ) [Decidable (n ∈ x)] : encode M a s x d (s n) = if n ∈ x then d (s n) else 0 := by
  classical
  simp [encode,Set.mem_image,sm.injective.eq_iff]

theorem deep_local (i : ℕ) : deep M a i ≤ localKernel M a i := by
  intro q hq
  obtain ⟨v,hv,rfl⟩ := (deep_mem M a).mp hq i le_rfl
  rw [local_mem,local_pull]
  exact (local_mem M a).mp hv

theorem skip {d z : ∀ j, Entry M a j}
    (eq : ∀ j, z j - pull M a (Nat.le_succ j) (z (j+1)) = d j)
    {i j k : ℕ} (h : i ≤ j) (e : j ≤ k) (zero : ∀ l, j ≤ l → l < k → d l = 0) :
    pull M a h (z j) = pull M a (h.trans e) (z k) := by
  induction k,e using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [ih (fun l hl el => zero l hl (by omega)),
      sub_eq_zero.mp ((eq k).trans (zero k hk (by omega))),twice]

theorem read_bits {i : ℕ} {s : ℕ → ℕ} {d : ∀ j, Entry M a j}
    (sm : StrictMono s) (hd : ∀ j, d j ∈ localKernel M a j)
    (late : ∀ n, ∃ e : i ≤ s n, ¬ ∃ u ∈ localKernel M a (s (n+1)), ∃ h : i ≤ s (n+1),
          pull M a h u = pull M a e (d (s n)))
    (z : Set ℕ → ∀ j, Entry M a j)
    (hz : ∀ x j, z x j - pull M a (Nat.le_succ j) (z x (j+1)) = encode M a s x d j)
    {x y : Set ℕ} (eq : z x i - z y i ∈ deep M a i) : x = y := by
  classical
  let u := fun j => z x j - z y j
  let b := fun j => encode M a s x d j - encode M a s y d j
  have rel (j) : u j - pull M a (Nat.le_succ j) (u (j+1)) = b j := by
    unfold b u
    rw [map_sub,← hz,← hz]
    abel
  have hu (j) (e : i ≤ j) : u j ∈ localKernel M a j := by
    induction j,e using Nat.le_induction with
    | base => exact deep_local M a i eq
    | succ j hj ih =>
      have hb (w : Set ℕ) : encode M a s w d j ∈ localKernel M a j := by
        unfold encode
        split
        · exact hd j
        · exact Submodule.zero_mem _
      have h := (localKernel M a j).sub_mem ih ((localKernel M a j).sub_mem (hb x) (hb y))
      change u j - b j ∈ _ at h
      rw [← rel,sub_sub_cancel,local_mem,local_pull] at h
      exact (local_mem M a).mpr h
  have start (n) (e : i ≤ s n) (prev : ∀ m < n, m ∈ x ↔ m ∈ y) :
      pull M a e (u (s n)) ∈ deep M a i := by
    have h := skip M a rel (le_refl i) e (by
      intro j _ hj
      have aeq : j ∈ s '' x ↔ j ∈ s '' y := by
        constructor
        · rintro ⟨m,hm,rfl⟩
          exact ⟨m,(prev m (sm.lt_iff_lt.mp hj)).mp hm,rfl⟩
        · rintro ⟨m,hm,rfl⟩
          exact ⟨m,(prev m (sm.lt_iff_lt.mp hj)).mpr hm,rfl⟩
      simp only [b,encode,aeq,sub_self])
    rw [← h]
    simpa [pull,pre,u] using eq
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨e,ne⟩ := late n
    have f := sm (Nat.lt_succ_self n)
    have between := skip M a rel (e.trans (Nat.le_succ _)) (show s n + 1 ≤ s (n+1) from f) (by
      intro j l r
      have miss (w : Set ℕ) : j ∉ s '' w := by
        rintro ⟨m,_,rfl⟩
        have h₁ := sm.lt_iff_lt.mp r
        have h₂ := sm.lt_iff_lt.mp (show s n < s m from l)
        omega
      simp only [b,encode,miss,ite_false,sub_self])
    have t := e.trans f.le
    obtain ⟨v,hv,ev⟩ := (deep_mem M a).mp (start n e ih) _ t
    have diff : pull M a t (v - u (s (n+1))) = pull M a e (b (s n)) := by
      rw [map_sub,ev,← between,← rel,map_sub _ (u (s n)),twice]
    have ok := (localKernel M a _).sub_mem hv (hu _ t)
    unfold b at diff
    rw [encode_at M a sm,encode_at M a sm] at diff
    by_cases hx : n ∈ x <;> by_cases hy : n ∈ y
    · exact iff_of_true hx hy
    · exfalso
      exact ne ⟨_,ok,t,by simpa [hx,hy] using diff⟩
    · exfalso
      refine ne ⟨_,(localKernel M a _).neg_mem ok,t,?_⟩
      rw [map_neg,diff]
      simp [hx,hy]
    · exact iff_of_false hx hy

/-- The endomorphisms invisible on every skeleton of this particular object. -/
def skeletalKernel := {u : M.T a.val.base ⟶ M.T a.val.base //
  ∀ j : ℕ, M.arrow ((layers a.val.base).incl ⟨j⟩) ≫ u = 0}

theorem skeletal_phantom (u : skeletalKernel M a) (A : H)
    (hA : CompactSpec.Compact A)
    (g : A ⟶ M.T a.val.base) : g ≫ u.val = 0 := by
  obtain ⟨j,v,hv⟩ := (Telescope.compactMaps _ _ ((layers a.val.base).telescope M) A hA).1 g
  change v ≫ M.arrow ((layers a.val.base).incl j) = g at hv
  rw [← hv,Category.assoc,u.property j.down,comp_zero]

theorem sum_kernel (z : ∀ j, Entry M a j)
    (hz : ∀ j, z j - pull M a (Nat.le_succ j) (z (j+1)) ∈ localKernel M a j) :
    ∃ u : skeletalKernel M a, ∀ j : ℕ,
      inc (layerCone M a.val.base) ⟨j⟩ ≫ z j = u.val := by
  let f := fun j : ℕ => inc (layerCone M a.val.base) ⟨j⟩ ≫ z j
  have fixed (j : ℕ) : f j = f 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h := (local_mem M a).mp (hz j)
      rw [Preadditive.comp_sub,local_pull,sub_eq_zero] at h
      exact h.symm.trans ih
  refine ⟨⟨f 0,?_⟩,fixed⟩
  intro j
  rw [← fixed j]
  exact (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨j⟩)).1 _).1 _).mpr ⟨z j,rfl⟩

def extendible (i : ℕ) : Submodule ℤ (Rep M a i) :=
  (deep M a i).comap (boundary M a i)

theorem extendible_iff (i : ℕ) (t : Rep M a i) :
    t ∈ extendible M a i ↔ ∀ j (e : i ≤ j), ∃ u : Rep M a j, suspendedStep M a e ≫ u = t := by
  change boundary M a i t ∈ deep M a i ↔ _
  rw [deep_mem]
  constructor
  · intro h j e
    obtain ⟨v,hv,ev⟩ := h j e
    obtain ⟨u,hu,_⟩ := lift_boundary M a e v ((local_mem M a).mp hv) (𝟙 _) t
      (by rw [Category.comp_id]; exact ev.symm)
    exact ⟨u,hu⟩
  · intro h j e
    obtain ⟨u,rfl⟩ := h j e
    refine ⟨boundary M a j u,(local_mem M a).mpr ?_,(boundary_step M a e u).symm⟩
    exact (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨j⟩)).2.1 _).1 _).mpr ⟨u,rfl⟩

include hp ha in
/-- Failure produces Cantor many distinguishable local data at arbitrarily late
stages. The second coordinate forgets every map extending to each finite stage. -/
theorem cantor_obstruction (bad : ¬ VanishingLifts M a F w) (n : ℕ) :
    ∃ i ≥ n, Nonempty (Set ℕ ↪ skeletalKernel M a × (Rep M a i ⧸ extendible M a i)) := by
  obtain ⟨k,hk,q,hq,gap⟩ := local_gap M a F w p hp ha bad n
  obtain ⟨s,d,sm,hd,late⟩ := sparse M a hq gap
  let i := k+1
  have sol (x : Set ℕ) : ∃ z : ∀ j, Entry M a j, ∀ j,
      z j - pull M a (Nat.le_succ j) (z (j+1)) = encode M a s x d j :=
    sum_exists M a (encode M a s x d)
  choose z hz using sol
  choose u hu using fun x => sum_kernel M a (z x) (by
    intro j
    rw [hz]
    unfold encode
    split
    · exact hd _
    · exact Submodule.zero_mem _)
  have lifts (v : skeletalKernel M a) :
      ∃ r : Entry M a i, inc (layerCone M a.val.base) ⟨i⟩ ≫ r = v.val :=
    (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨i⟩)).1 _).1 _).mp (v.property i)
  choose r hr using lifts
  have diff (x : Set ℕ) : ∃ t, boundary M a i t = z x i - r (u x) := by
    apply (((Triangles.exactness (inferInstance : Preadditive H)
      ((layerCone M a.val.base).ι.app ⟨i⟩)).2.1 (M.T a.val.base)).1 _).mp
    change inc (layerCone M a.val.base) ⟨i⟩ ≫ (z x i - r (u x)) = 0
    rw [Preadditive.comp_sub,hu,hr,sub_self]
  choose t ht using diff
  refine ⟨i,by omega,⟨⟨fun x => (u x,(extendible M a i).mkQ (t x)),?_⟩⟩⟩
  intro x y e
  obtain ⟨eu,et⟩ := Prod.mk.inj e
  have h := (Submodule.Quotient.eq (extendible M a i)).mp et
  change boundary M a i (t x - t y) ∈ deep M a i at h
  rw [map_sub,ht,ht,eu,sub_sub_sub_cancel_right] at h
  exact read_bits M a sm hd late z hz h

include hp ha in
theorem of_countable_local (hc : Countable (skeletalKernel M a))
    (n : ℕ) (hr : ∀ i ≥ n, Countable (Rep M a i ⧸ extendible M a i)) :
    VanishingLifts M a F w := by
  by_contra bad
  obtain ⟨i,hi,⟨e⟩⟩ := cantor_obstruction M a F w p hp ha bad n
  haveI := hr i hi
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat
    (skeletalKernel M a × (Rep M a i ⧸ extendible M a i))
  exact Function.cantor_injective _ (hf.comp e.injective)


abbrev CellMaps (i : ℕ) := sourceCell M a (i+1) ⟶ M.T a.val.base

/-- Possible changes to an extension over one layer, measured using only
the ordinary local kernels at finite stages. -/
def changes (i j : ℕ) : Submodule ℤ (CellMaps M a i) :=
  ((localKernel M a (i+1+j)).map (pull M a (Nat.le_add_right (i+1) j))).comap
    (pre (fromTail M a (i+1)))

theorem change_mem (i j : ℕ) (t : CellMaps M a i) :
    t ∈ changes M a i j ↔
      ∃ v ∈ localKernel M a (i+1+j),
        pull M a (Nat.le_add_right (i+1) j) v = fromTail M a (i+1) ≫ t := Iff.rfl

theorem change_anti (i : ℕ) : Antitone (changes M a i) := by
  intro j k h t ht
  obtain ⟨v,hv,e⟩ := (change_mem M a i k t).mp ht
  refine (change_mem M a i j t).mpr
    ⟨pull M a (Nat.add_le_add_left h _) v,(local_mem M a).mpr ?_,?_⟩
  · rw [local_pull]
    exact (local_mem M a).mp hv
  · rw [twice]
    exact e

open JointGeometry.StableModels.SuspensionGeometry.Specs

theorem change_previous (i : ℕ) (t : CellMaps M a i) :
    pull M a (Nat.le_succ i) (fromTail M a (i+1) ≫ t) = 0 := by
  let A := suspensionFunctor.map (attaching M a i)
  have h : L.map A ≫ L.map (convenientCofiberInclusion A) = 0 :=
    (((Triangles.exactness (inferInstance : Preadditive H) A).1 _).1 _).mpr
      ⟨𝟙 _,Category.comp_id _⟩
  change (seq M a.val).map (homOfLE (Nat.le_succ i)) ≫
    (bd (layerCone M a.val.base) ⟨i+1⟩ ≫ L.map (convenientCofiberInclusion A)) ≫ t = 0
  rw [Category.assoc,← Category.assoc,slide,Category.assoc]
  change _ ≫ L.map A ≫ L.map (convenientCofiberInclusion A) ≫ t = 0
  rw [← Category.assoc (L.map A),h,zero_comp,comp_zero]

include hp ha in
theorem incomplete_local_cells (bad : ¬ VanishingLifts M a F w) (m : ℕ) :
    ∃ i ≥ m, ∃ t : ℕ → CellMaps M a i,
      (∀ j k, j ≤ k → t k - t j ∈ changes M a i j) ∧
      ¬ ∃ v, ∀ j, v - t j ∈ changes M a i j := by
  obtain ⟨i,hi,q,hq,gap⟩ := local_gap M a F w p hp ha bad m
  let r := fun j => Nat.le_add_right (i+1) j
  choose v hv ev using fun j => (deep_mem M a).mp hq _ ((Nat.le_succ i).trans (r j))
  let u := fun j => pull M a (r j) (v j)
  have eu (j) : pull M a (Nat.le_succ i) (u j) = q := (twice M a _ _ _).trans (ev j)
  have fact (j : ℕ) : ∃ t : CellMaps M a i, fromTail M a (i+1) ≫ t = u j - u 0 := by
    apply source_factor M a (i+1)
    change pull M a (Nat.le_succ i) (u j - u 0) = 0
    rw [map_sub,eu,eu,sub_self]
  choose t ht using fact
  refine ⟨i,hi,t,?_,?_⟩
  · intro j k h
    let e := Nat.add_le_add_left h (i+1)
    have mem : pull M a e (v k) ∈ localKernel M a (i+1+j) := by
      rw [local_mem,local_pull]
      exact (local_mem M a).mp (hv k)
    refine (change_mem M a i j _).mpr ⟨_,(localKernel M a _).sub_mem mem (hv j),?_⟩
    rw [map_sub,twice,Preadditive.comp_sub,ht,ht,sub_sub_sub_cancel_right]
  · rintro ⟨z,hz⟩
    apply gap
    refine ⟨fromTail M a (i+1) ≫ z + u 0,(deep_mem M a).mpr ?_,?_⟩
    · intro k h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨b,hb,eb⟩ := (change_mem M a i j _).mp (hz j)
      refine ⟨_,(localKernel M a _).add_mem hb (hv j),?_⟩
      rw [map_add,eb,Preadditive.comp_sub,ht]
      change _ - (_ - _) + u j = _
      abel
    · rw [map_add,change_previous,zero_add,eu]

include hp ha in
theorem of_compact_changes (m : ℕ)
    [∀ i, TopologicalSpace (CellMaps M a i)] [∀ i, ContinuousSub (CellMaps M a i)]
    [∀ i, CompactSpace (CellMaps M a i)]
    (cl : ∀ i ≥ m, ∀ j, IsClosed (changes M a i j : Set (CellMaps M a i))) :
    VanishingLifts M a F w := by
  by_contra bad
  obtain ⟨i,hi,t,h,miss⟩ := incomplete_local_cells M a F w p hp ha bad m
  let S := fun j => {v : CellMaps M a i | v - t j ∈ changes M a i j}
  have hs (j) : IsClosed (S j) :=
    (cl i hi j).preimage (continuous_id.sub (continuous_const (y := t j)))
  have anti (j) : S (j+1) ⊆ S j := by
    intro v hv
    have r := (changes M a i j).add_mem (change_anti M a i (Nat.le_succ j) hv)
      (h j (j+1) (Nat.le_succ j))
    rw [sub_add_sub_cancel] at r
    exact r
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S anti
    (fun j => ⟨t j,h j j le_rfl⟩) (hs 0).isCompact hs
  exact miss ⟨z,Set.mem_iInter.mp hz⟩


theorem deep_zero_of_factor {i j : ℕ} (e : i ≤ j)
    (r : (suspensionFunctor ⋙ L).obj (M.obj a.val.base).E ⟶ sl M a j)
    (hr : suspendedInclusion M a i ≫ r = suspendedStep M a e)
    {q : Entry M a i} (hq : q ∈ deep M a i) : q = 0 := by
  obtain ⟨v,hv,rfl⟩ := (deep_mem M a).mp hq j e
  obtain ⟨t,ht⟩ := (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨j⟩)).2.1 (M.T a.val.base)).1 v).mp
      ((local_mem M a).mp hv)
  change boundary M a j t = v at ht
  rw [← ht,← boundary_step,← hr,Category.assoc]
  exact (((Triangles.exactness (inferInstance : Preadditive H)
    ((layerCone M a.val.base).ι.app ⟨i⟩)).2.2 (M.T a.val.base)).1 _).mpr ⟨r ≫ t,rfl⟩

open P202.Cellular

include hp ha in
theorem of_skeletal_maps
    (Hfix : ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧
      ∃ r : ThomFunctorSpec.Over a.val.base ((layers a.val.base).stage ⟨j⟩),
      ∀ x, x ∈ skeleton a.val.base.X i → (r.g x).val = x) :
    VanishingLifts M a F w := by
  intro i
  obtain ⟨j,e,r,hr⟩ := Hfix i
  have f : ((layers a.val.base).incl ⟨i⟩).thenMap r =
      (layers a.val.base).step (show (⟨i⟩ : Filtration.Index) ≤ ⟨j⟩ from e) :=
    overExt fun x => Subtype.ext (hr _ x.property)
  have eq : suspendedInclusion M a i ≫ (suspensionFunctor ⋙ L).map (M.map r) =
      suspendedStep M a e := by
    change (suspensionFunctor ⋙ L).map (M.map ((layers a.val.base).incl ⟨i⟩)) ≫ _ = _
    rw [← CategoryTheory.Functor.map_comp,← M.compose,f]
    rfl
  have z := deep_zero_of_factor M a e _ eq (realized_deep M a F w p hp ha i)
  obtain ⟨v,c,l,h⟩ := hp i i le_rfl
  exact ⟨v,c,l,(show v a = p i by simpa [restrict] using h).trans z⟩

include hp ha in
theorem of_dimension (n : ℕ) (hn : ∀ x, x ∈ skeleton a.val.base.X n) :
    VanishingLifts M a F w := by
  apply of_skeletal_maps M a F w p hp ha
  intro i
  have h : ∀ x, x ∈ skeleton a.val.base.X (max i n : ℕ) :=
    fun x => (((layers a.val.base).step (show (⟨n⟩ : Filtration.Index) ≤ ⟨max i n⟩ from
      le_max_right i n)).g ⟨x,hn x⟩).property
  exact ⟨max i n,le_max_left _ _,
    ⟨⟨fun x => ⟨x,h x⟩,continuous_id.subtype_mk _⟩,fun _ => rfl⟩,fun _ _ => rfl⟩

end Relative

open Double Interchange.Glue

/-- Compare the double with the target cofiber at the same stage. -/
theorem relative_double_iff :
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : Vertex B)
        (p : ∀ i : ℕ, Entry M a i),
        (∀ i, Realized M F w G a i (p i)) →
        defect M F w (G a).base = 0 →
        ∀ i : ℕ, defect M F w (Double.vertex i a).val.base = 0 ↔
          p i ≫ Layers.quotient M a (i+1) = 0 := by
  intro B F M w inst G x hx a p hp ha i
  rw [Double.realized_defect_iff M w a i F (p i) (hp i) ha]
  change _ ↔ p i ≫ inc (layerCone M a.val.base) ⟨i⟩ = 0
  constructor
  · intro e
    have iso : IsIso (M.arrow (down i a)) := w _ (weak_collapse a.val.base.X i)
    obtain ⟨d,dl,dr⟩ := cone_map i a M
    have side (b : Bool) (u : ThomFunctorSpec.Over a.val.base (cyl i a))
        (hu : u.thenMap (down i a) = (into i a b).mor) :
        M.arrow (into i a b).mor ≫ inv (M.arrow (down i a)) ≫ d = M.arrow u ≫ d := by
      rw [← hu,arrowThen,Category.assoc,IsIso.hom_inv_id_assoc]
    have h := congrArg (fun q => q ≫ inv (M.arrow (down i a)) ≫ d) e
    rw [Category.assoc,Category.assoc,side false (left i a) rfl,
      side true (right i a) rfl,dl,dr,Limits.comp_zero] at h
    exact h
  · intro hz
    obtain ⟨t,ht⟩ := (((Triangles.exactness inst
      ((layerCone M a.val.base).ι.app ⟨i⟩)).1 _).2 (p i)).mp hz
    change t ≫ M.arrow ((layers a.val.base).incl ⟨i⟩) = p i at ht
    have eq : ((layers a.val.base).incl ⟨i⟩).thenMap (into i a false).mor =
        ((layers a.val.base).incl ⟨i⟩).thenMap (into i a true).mor :=
      overExt fun z => agree i a z.property
    rw [← ht,Category.assoc,Category.assoc,← arrowThen,← arrowThen,eq]

/-- Persistent corrections are equivalent to lifts vanishing at the chosen vertex. -/
theorem relative_corrections_iff :
  ∀ (B : BU) (F : BottSystem B) (M : Realization B) (w : M.Invariance) [Preadditive H],
    let G := connectedFamily B
    ∀ x : ∀ i : ℕ, Values M G i,
      (∀ i, Coherent M G (x i) ∧ Lifts M F w G (x i)) →
      ∀ (a : Vertex B)
        (p : ∀ i : ℕ, Entry M a i),
        (∀ i, Realized M F w G a i (p i)) →
        defect M F w (G a).base = 0 →
        ((∀ i, ∃ v : Values M G i, Coherent M G v ∧ Lifts M F w G v ∧ v a = 0) ↔
          ∀ i, p i ∈ Persistent.group M a i) := by
  intro B F M w inst G x hx a p hp ha
  exact (Persistent.invisible_iff M a F w).symm.trans
    ((Persistent.solvable_iff_invisible M a p F w hp).symm.trans
      (Persistent.solvable_iff M a p))

end IndexGeometry.TOP05.ThomFunctor.Exterior.RelativeTower.Network
