import SK149Tail

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy Global366.GainLink.Packet Global366.GainLink
open Global366.RealLocal MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 8100

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n : ℕ}
  (d : Presentation x y P S L n)

variable (T : Family E) (Y : System E (Module.finrank ℚ E) n)
  (t : (E →ₐ[ℚ] ℂ) → P → ℝ) (st : ℕ → Stage d)

/-- Graph norm on columns, expressed in the coordinates used by positiveBound.
The coordinates of the identity block in b.rows occur a second time in the first sum. -/
def graphSquare (b : Stage d) (τ : E →ₐ[ℚ] ℂ) (w : Coord n S → ℂ) : ℝ :=
  (∑ j : Coord n S, ‖∑ c, euclideanRow
    (fun i : Coord n S => if j = i then (1:E) else 0) τ c * w c‖^2) +
  ∑ i : Padded d, Real.exp (-2 * scaledMass d i) *
    ‖∑ c, euclideanRow (fun j => (b.rows i j : E)) τ c * w c‖^2

/-- The two quantitative consequences needed from rounding, at H = k.
The first only uses the absolute values of the rounded coefficients. -/
structure Realizes : Prop where
  family : ∀ k, (st k).family = T
  system : ∀ k, (st k).Y = Y
  pad : ∀ k, padded d (st k)
  order : ∀ k, ordered d (st k)
  outside : ∀ k, support d (st k)
  scale : ∀ (i : ↥d.positiveMass) (τ : E →ₐ[ℚ] ℂ),
    Tendsto (fun k : ℕ => Real.exp (-(k:ℝ) - scaledMass d (.inl i)) * ‖τ ((st k).a i)‖)
      atTop (𝓝 (t τ i.val))
  forms : ∀ τ w, Tendsto (fun k : ℕ => Real.exp (-2 * (k:ℝ)) * graphSquare d (st k) τ w)
    atTop (𝓝 (dualSquare w))

theorem Realizes.admissible (hr : Realizes d T Y t st)
    (hw : Wdata x y T) (hs : SlotStable x y T) (hy : d.ExactFamily Y T) (k : ℕ) :
    inputs d (st k) := by
  refine ⟨?_,?_,?_,hr.pad k,hr.order k,hr.outside k⟩
  · rwa [hr.family k]
  · rwa [hr.family k]
  · rwa [hr.family k,hr.system k]

def baseG {n : ℕ} : Option S → ℝ
  | none => gram n
  | some _ => 0

def BlockLimit : Prop :=
  ∀ h : Option S, Tendsto (fun k : ℕ => graphG d (st k) h + (ShortRows.size n h:ℝ) * (k:ℝ))
    atTop (𝓝 (baseG (n := n) h))

def FlagLimit : Prop :=
  ∀ (p : Nat.Primes) (v : PPlace E p.val),
    Tendsto (fun k : ℕ => graphFlag d (st k) p v) atTop
      (𝓝 (flagSum n ((T p v).w * Real.log p.val) (flagHeight (T p v).f)))

/-- All frame variables precede the stages, including Y and t. -/
def StageExistence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ a c : K, Nonrational a c → ∀ F : Family K, Wdata a c F → SlotStable a c F →
    ∀ m : ℕ, 0 < m → Even m →
    ∀ (I J M : Type) [Fintype I] [Fintype J] [Fintype M]
      (D : Presentation a c I J M m), D.Regular →
    ∀ Z : System K (Module.finrank ℚ K) m, D.ExactFamily Z F →
    ∀ u : (K →ₐ[ℚ] ℂ) → I → ℝ, D.positiveBound u → ∃ s, Realizes D F Z u s

/-- Work only along realizations, with no uniformity over scales k required. -/
def Along (Q : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {a c : K}
    {I J M : Type} [Fintype I] [Fintype J] [Fintype M] {m : ℕ}
    (D : Presentation a c I J M m), Family K → (ℕ → Stage D) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ a c : K, Nonrational a c → ∀ F : Family K, Wdata a c F → SlotStable a c F →
    ∀ m : ℕ, 0 < m → Even m →
    ∀ (I J M : Type) [Fintype I] [Fintype J] [Fintype M]
      (D : Presentation a c I J M m), D.Regular →
    ∀ Z : System K (Module.finrank ℚ K) m, D.ExactFamily Z F →
    ∀ u : (K →ₐ[ℚ] ℂ) → I → ℝ, D.positiveBound u → ∀ s, Realizes D F Z u s → Q D F s

def EachStage (Q : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {a c : K}
    {I J M : Type} [Fintype I] [Fintype J] [Fintype M] {m : ℕ}
    (D : Presentation a c I J M m), Stage D → Prop) : Prop :=
  Along (fun D _ s => ∀ k, Q D (s k))

def Quotients : Prop := Along (fun D _ s => BlockLimit D s)
def Centered : Prop := Along (fun D F s => FlagLimit D F s)

end
end Erdos366.Skeleton.Neutral
