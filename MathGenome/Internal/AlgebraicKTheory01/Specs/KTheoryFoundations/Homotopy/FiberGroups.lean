import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

/-! The based path-fiber sequence in the common topological models. -/

noncomputable section

open scoped unitInterval _root_.Topology Topology.Homotopy

namespace KTheoryFoundations.FiberGroupSpec

open TopologyModelSpec

variable {X Y X' Y' : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  {x : X} {y : Y} {x' : X'} {y' : Y'}

/-- Exactness for pointed sets at the middle term. -/
def PointedExact {A B C : Type*} (a : A → B) (b : B → C) (c₀ : C) : Prop :=
  ∀ z, b z = c₀ ↔ ∃ w, a w = z

def projection (f : BasedMap x y) : BasedMap (fiberBasepoint f) x :=
  ⟨fiberProjection f.map y, rfl⟩

/-- The based map of path fibers induced by a strictly commuting square. -/
def squareFiberMap {f : BasedMap x y} {g : BasedMap x' y'}
    (a : BasedMap x x') (b : BasedMap y y') (h : b.map.comp f.map = g.map.comp a.map) :
    BasedMap (fiberBasepoint f) (fiberBasepoint g) where
  map := ⟨fun p ↦ ⟨(a.map p.val.1, b.map.comp p.val.2),
      (congrArg b.map p.property.1).trans (DFunLike.congr_fun h p.val.1),
      (congrArg b.map p.property.2).trans b.point⟩,
    ((a.map.continuous.comp continuous_fst).prodMk
       ((ContinuousMap.continuous_postcomp b.map).comp continuous_snd)).comp
       continuous_subtype_val |>.subtype_mk _⟩
  point := by
    apply Subtype.ext
    apply Prod.ext
    · exact a.point
    · ext t
      exact b.point

abbrev Cubes (n : ℕ) (x : X) := ↥(GenLoop (Fin n) X x)

/-- Postcomposition on cubes, with the compact-open topology. -/
def cubesMap (n : ℕ) (f : BasedMap x y) :
    BasedMap (GenLoop.const : Cubes n x) (GenLoop.const : Cubes n y) where
  map := ⟨P202Specs.Topology.cubeMap f,
    ((ContinuousMap.continuous_postcomp f.map).comp continuous_subtype_val).subtype_mk _⟩
  point := by ext t; exact f.point

/-- Inserting a path parameter as the first coordinate of a cube. -/
def cubeShift (n : ℕ) (p : Cubes (n + 1) x) : Cubes n (loopBasepoint x) :=
  let F : C((Fin n → I) × I, X) := p.val.comp
    ⟨fun q ↦ Fin.cons q.2 q.1, by
      apply continuous_pi
      intro j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simpa only [Fin.cons_zero] using
          (continuous_snd : Continuous (Prod.snd : (Fin n → I) × I → I))
      · simpa only [Fin.cons_succ, Function.comp_def] using (continuous_apply i).comp
          (continuous_fst : Continuous (Prod.fst : (Fin n → I) × I → Fin n → I))⟩
  ⟨⟨fun u ↦ ⟨F.curry u,
          p.property _ ⟨0, Or.inl (by change Fin.cons (α := fun _ ↦ I) 0 u 0 = 0; simp)⟩,
          p.property _ ⟨0, Or.inr (by change Fin.cons (α := fun _ ↦ I) 1 u 0 = 1; simp)⟩⟩,
      continuous_induced_rng.mpr F.curry.continuous⟩,
    fun u ⟨i, hi⟩ ↦ by
      apply Path.ext
      funext t
      exact p.property _ ⟨i.succ, by simpa using hi⟩⟩

def componentExactness : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y),
    PointedExact (piZeroMap (loopMap f).map) (piZeroMap (loopsToFiber f).map)
      (ZerothHomotopy.mk (fiberBasepoint f)) ∧
    PointedExact (piZeroMap (loopsToFiber f).map) (piZeroMap (projection f).map)
      (ZerothHomotopy.mk x) ∧
    PointedExact (piZeroMap (projection f).map) (piZeroMap f.map) (ZerothHomotopy.mk y)

/-- The sequence on components of based cubical mapping spaces. -/
def cubicalExactness : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y) (n : ℕ),
    PointedExact (piZeroMap (cubesMap n (loopMap f)).map)
      (piZeroMap (cubesMap n (loopsToFiber f)).map)
      (ZerothHomotopy.mk (GenLoop.const : Cubes n (fiberBasepoint f))) ∧
    PointedExact (piZeroMap (cubesMap n (loopsToFiber f)).map)
      (piZeroMap (cubesMap n (projection f)).map)
      (ZerothHomotopy.mk (GenLoop.const : Cubes n x)) ∧
    PointedExact (piZeroMap (cubesMap n (projection f)).map)
      (piZeroMap (cubesMap n f).map)
      (ZerothHomotopy.mk (GenLoop.const : Cubes n y))

/-- Path components of based cube maps are relative homotopy classes. -/
def cubeClasses : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ),
    ∃ e : HomotopyGroup.Pi n X x ≃ PiZero (Cubes n x),
      ∀ p : Cubes n x, e (Quotient.mk _ p) = ZerothHomotopy.mk p

/-- In positive degrees the dimension shift preserves the products. -/
def positiveShift : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (x : X) (n : ℕ),
    ∃ e : PiSucc (n + 1) x ≃* PiSucc n (loopBasepoint x),
      ∀ p : Cubes (n + 2) x, e (Quotient.mk _ p) = Quotient.mk _ (cubeShift (n + 1) p)

/-- The shifted degree zero is the components of the loop space, with
concatenation in the common homotopy-group convention. -/
def componentShift : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] (x : X),
    ∃ e : PiSucc 0 x ≃ PiZero (Loops x),
      (∀ p : Cubes 1 x, e (Quotient.mk _ p) =
        ZerothHomotopy.mk (genLoopEquivOfUnique (Fin 1) p)) ∧
      (∀ p q : Loops x, e (e.symm (ZerothHomotopy.mk p) * e.symm (ZerothHomotopy.mk q)) =
        ZerothHomotopy.mk (q.trans p))

/-- Transposition of the path parameters when looping a homotopy fiber. -/
def loopFiberComparison : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y),
    ∃ e : Loops (fiberBasepoint f) ≃ₜ HomotopyFiber (loopMap f).map (loopBasepoint y),
      e (loopBasepoint (fiberBasepoint f)) = fiberBasepoint (loopMap f) ∧
      (∀ p t, (e p).val.1 t = (p t).val.1) ∧
      (∀ p s t, (e p).val.2 s t = (p t).val.2 s)

/-- The connecting map on cubical representatives is natural in based squares. -/
def boundaryNaturality : Prop :=
  ∀ {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {x : X} {y : Y} {x' : X'} {y' : Y'}
    {f : BasedMap x y} {g : BasedMap x' y'} (a : BasedMap x x') (b : BasedMap y y')
    (h : b.map.comp f.map = g.map.comp a.map) (n : ℕ) (p : Cubes (n + 1) y),
    (cubesMap n (squareFiberMap a b h)).map
        ((cubesMap n (loopsToFiber f)).map (cubeShift n p)) =
      (cubesMap n (loopsToFiber g)).map (cubeShift n ((cubesMap (n + 1) b).map p))

/-- The exact pairs in positive degrees. The boundary comes from insertion
after currying a cube. -/
def groupExactness : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y) (n : ℕ),
    ∃ δ : PiSucc (n + 1) y →* PiSucc n (fiberBasepoint f),
      (∀ p : Cubes (n + 2) y, δ (Quotient.mk _ p) =
        Quotient.mk _ ((cubesMap (n + 1) (loopsToFiber f)).map (cubeShift (n + 1) p))) ∧
      PointedExact (piSuccMap (n + 1) f) δ 1 ∧
      PointedExact δ (piSuccMap n (projection f)) 1 ∧
      PointedExact (piSuccMap n (projection f)) (piSuccMap n f) 1

/-- The tail of the long exact sequence, including the boundary into
the pointed set of components of the fiber. -/
def terminalExactness : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y),
    ∃ e : PiSucc 0 y ≃ PiZero (Loops y),
      (∀ p : Cubes 1 y, e (Quotient.mk _ p) =
        ZerothHomotopy.mk (genLoopEquivOfUnique (Fin 1) p)) ∧
      PointedExact (piSuccMap 0 f) (piZeroMap (loopsToFiber f).map ∘ e)
        (ZerothHomotopy.mk (fiberBasepoint f)) ∧
      PointedExact (piZeroMap (loopsToFiber f).map ∘ e) (piZeroMap (projection f).map)
        (ZerothHomotopy.mk x) ∧
      PointedExact (piZeroMap (projection f).map) (piZeroMap f.map) (ZerothHomotopy.mk y)

/-- The sequence after looping, in the group models obtained by dimension
shift. Here degree zero uses the fundamental-group model for loop components. -/
def loopedGroupExactness : Prop :=
  ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y) (n : ℕ),
    PointedExact (piSuccMap n (loopMap f)) (piSuccMap n (loopsToFiber f)) 1 ∧
    PointedExact (piSuccMap n (loopsToFiber f)) (piSuccMap n (projection f)) 1 ∧
    PointedExact (piSuccMap n (projection f)) (piSuccMap n f) 1

/-- The dimension shifts take induced maps to the maps of the loop spaces,
including the induced map of loop components. -/
def shiftNaturality : Prop :=
  (∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y),
    ∃ (eX : PiSucc 0 x ≃ PiZero (Loops x)) (eY : PiSucc 0 y ≃ PiZero (Loops y)),
      (∀ p : Cubes 1 x, eX (Quotient.mk _ p) =
        ZerothHomotopy.mk (genLoopEquivOfUnique (Fin 1) p)) ∧
      (∀ p : Cubes 1 y, eY (Quotient.mk _ p) =
        ZerothHomotopy.mk (genLoopEquivOfUnique (Fin 1) p)) ∧
      ∀ u, eY (piSuccMap 0 f u) = piZeroMap (loopMap f).map (eX u)) ∧
  (∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : BasedMap x y) (n : ℕ),
    ∃ (eX : PiSucc (n + 1) x ≃* PiSucc n (loopBasepoint x))
      (eY : PiSucc (n + 1) y ≃* PiSucc n (loopBasepoint y)),
      (∀ p : Cubes (n + 2) x, eX (Quotient.mk _ p) = Quotient.mk _ (cubeShift (n + 1) p)) ∧
      (∀ p : Cubes (n + 2) y, eY (Quotient.mk _ p) = Quotient.mk _ (cubeShift (n + 1) p)) ∧
      ∀ u, eY (piSuccMap (n + 1) f u) = piSuccMap n (loopMap f) (eX u))

end KTheoryFoundations.FiberGroupSpec
